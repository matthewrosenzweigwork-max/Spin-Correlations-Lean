module

public import SpinCorrelations.Lib.Chain.IntervalSum
public import SpinCorrelations.Definitions

/-!
# The effective fields of a word (lines 652-677)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

theorem spinN_congr {n : ℕ} {σ τ : Config n} {x : ℕ} (h : ∀ hx : x < n, σ ⟨x, hx⟩ = τ ⟨x, hx⟩) :
    spinN σ x = spinN τ x := by
  unfold spinN
  split_ifs with hx
  · rw [h hx]
  · rfl

/-- The letters of a word at the offsets that do not carry a variable spin do not depend on the sign vector. -/
theorem letter_fixed {m i : ℕ} (t t' : ℕ → Bool) (h : i < 5 ∨ 4 * m + 4 ≤ i) : letter m t i = letter m t' i := by
  rcases h with h | h
  · unfold letter; split_ifs <;> first | rfl | omega
  · by_cases h1 : 4 * m + 6 ≤ i
    · rw [letter_last h1, letter_last h1]
    · obtain rfl | rfl : i = 4 * m + 4 ∨ i = 4 * m + 5 := by omega
      · rw [letter_zero_mod (by omega) (by omega), letter_zero_mod (by omega) (by omega)]
      · rw [letter_penultimate, letter_penultimate]

section

variable {n m a : ℕ} {h : a + wordLen m ≤ n}

theorem spinN_word {σ : Config n} {s : SignVec m} (hs : window a h σ = word s) {i : ℕ} (hi : i < wordLen m) :
    spinN σ (a + i) = (spin (letter m (signFun s) i) : ℝ) := by
  have h1 : σ ⟨a + i, by omega⟩ = letter m (signFun s) i := by
    rw [← word_eq_letter s ⟨i, hi⟩, ← hs]; rfl
  rw [spinN, dite_eq_left (show a + i < n by omega), h1]

/-- The spins of a word on the four sites `a_j - 1, …, a_j + 2` and on the next one are `-, s_j, -s_j, +, -`. -/
theorem spinN_word_group {σ : Config n} {s : SignVec m} (hs : window a h σ = word s) (j : Fin m) :
    spinN σ (a + 4 + 4 * j) = -1 ∧ spinN σ (a + 5 + 4 * j) = spin (s j) ∧
      spinN σ (a + 6 + 4 * j) = -spin (s j) ∧ spinN σ (a + 7 + 4 * j) = 1 ∧ spinN σ (a + 8 + 4 * j) = -1 := by
  have hj := j.2
  have hk : wordLen m = 4 * m + 10 := rfl
  have e : ∀ i, a + i + 4 * (j : ℕ) = a + (i + 4 * j) := fun i => by ring
  obtain ⟨h5, h6⟩ := (magnetization_word s).2 j
  rw [word_eq_letter] at h5 h6
  simp only [e]
  have h4 : letter m (signFun s) (4 + 4 * j) = false := letter_zero_mod (by omega) (by omega)
  have h7 : letter m (signFun s) (7 + 4 * j) = true := letter_three_mod (by omega) (by omega)
  have h8 : letter m (signFun s) (8 + 4 * j) = false := letter_zero_mod (by omega) (by omega)
  simp only at h5 h6
  rw [spinN_word hs (by omega), spinN_word hs (by omega), spinN_word hs (by omega), spinN_word hs (by omega),
    spinN_word hs (by omega), h4, h5, h6, h7, h8]
  cases s j <;> simp [spin]

theorem sum_range_four_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range (4 * m), g i =
      ∑ j ∈ Finset.range m, (g (4 * j) + g (4 * j + 1) + g (4 * j + 2) + g (4 * j + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [add_assoc]

theorem sum_range_shift {n a k : ℕ} (h : a + k ≤ n) (g : ℕ → ℝ) (h0 : ∀ x, ¬(a ≤ x ∧ x < a + k) → g x = 0) :
    ∑ x ∈ Finset.range n, g x = ∑ i ∈ Finset.range k, g (a + i) := by
  symm
  refine Finset.sum_of_injOn (fun i => a + i) ?_ ?_ ?_ ?_
  · intro i _ j _ hij; simp only at hij; omega
  · intro i hi
    have := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    exact Finset.mem_coe.2 (Finset.mem_range.2 (by simp only; omega))
  · intro x _ hx
    refine h0 x fun hc => hx ⟨x - a, ?_, ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))
    · simp only; omega
  · intro i _; rfl

/-- Lines 652-677: if two configurations agree outside the word interval `I` and carry the words
`w_m(s)`, `w_m(s')` on `I`, then their field and Ising energies differ by `s·v - s'·v`, with
`v_j = f_{a_j} - f_{a_j+1} - b_{a_j-1} - b_{a_j+1}` (`effField`). So on `𝓚_m` this part of the Hamiltonian is `diag(s·v)` plus
a function of the exterior spins only, which contains the scalar `c_I` and the two boundary bonds acting as fields on the
outer neighbours. The word term `V_I` adds `t V` with `t = γ^{k_m} ξ_I` (`WordFamily.wordT`), see `mul_inj_wordAt`. -/
theorem clEnergy_sub (γ : ℝ) (ω : Disorder n) {σ τ : Config n}
    (hst : ∀ x, x ∉ block n a (wordLen m) → σ x = τ x) {s s' : SignVec m} (hs : window a h σ = word s)
    (hs' : window a h τ = word s') :
    clEnergy γ ω σ - clEnergy γ ω τ =
      signDot s (effField γ ω m a h) - signDot s' (effField γ ω m a h) := by
  have hk : wordLen m = 4 * m + 10 := rfl
  have hfix : ∀ x, ¬(a + 5 ≤ x ∧ x < a + 4 + 4 * m) → spinN σ x = spinN τ x := by
    intro x hx
    by_cases hb : a ≤ x ∧ x < a + wordLen m
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hb.1
      rw [spinN_word hs (by omega), spinN_word hs' (by omega),
        letter_fixed (signFun s) (signFun s') (by omega)]
    · exact spinN_congr fun hx' => hst _ (by rw [mem_block]; exact hb)
  unfold clEnergy
  rw [← Finset.sum_sub_distrib, sum_range_shift (a := a + 4) (k := 4 * m) (by omega), sum_range_four_mul]
  · unfold signDot
    rw [← Finset.sum_sub_distrib, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.2
    obtain ⟨g4, g5, g6, g7, g8⟩ := spinN_word_group hs j
    obtain ⟨g4', g5', g6', g7', g8'⟩ := spinN_word_group hs' j
    have e0 : a + 4 + 4 * (j : ℕ) + 1 = a + 5 + 4 * j := by ring
    have e1 : a + 4 + (4 * (j : ℕ) + 1) = a + 5 + 4 * j := by ring
    have e2 : a + 4 + (4 * (j : ℕ) + 2) = a + 6 + 4 * j := by ring
    have e3 : a + 4 + (4 * (j : ℕ) + 3) = a + 7 + 4 * j := by ring
    have e4 : a + 5 + 4 * (j : ℕ) + 1 = a + 6 + 4 * j := by ring
    have e5 : a + 6 + 4 * (j : ℕ) + 1 = a + 7 + 4 * j := by ring
    have e6 : a + 7 + 4 * (j : ℕ) + 1 = a + 8 + 4 * j := by ring
    rw [e1, e2, e3, e0, e4, e5, e6, g4, g5, g6, g7, g8, g4', g5', g6', g7', g8']
    have f5 : siteFieldN γ ω (a + 5 + 4 * j) = siteField γ ω (a + 5 + 4 * j) (by omega) := by
      rw [siteFieldN, dite_eq_left]
    have f6 : siteFieldN γ ω (a + 6 + 4 * j) = siteField γ ω (a + 6 + 4 * j) (by omega) := by
      rw [siteFieldN, dite_eq_left]
    have b4 : bondN γ ω (a + 4 + 4 * j) = bondCoupling γ ω (a + 4 + 4 * j) (by omega) := by
      rw [bondN, dite_eq_left]
    have b6 : bondN γ ω (a + 6 + 4 * j) = bondCoupling γ ω (a + 6 + 4 * j) (by omega) := by
      rw [bondN, dite_eq_left]
    rw [f5, f6, b4, b6]
    have q : (spin (s j) : ℝ) * spin (s j) = 1 := by cases s j <;> simp [spin]
    have q' : (spin (s' j) : ℝ) * spin (s' j) = 1 := by cases s' j <;> simp [spin]
    simp only [effField]
    linear_combination (-bondN γ ω (a + 5 + 4 * j)) * q + bondN γ ω (a + 5 + 4 * j) * q'
  · intro x hx
    rw [hfix x (by omega), hfix (x + 1) (by omega), sub_self]

end

end SpinCorrelations

end
