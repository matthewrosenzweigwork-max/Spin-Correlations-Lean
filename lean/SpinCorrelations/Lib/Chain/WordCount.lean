module

public import SpinCorrelations.Lib.Chain.Letters
public import SpinCorrelations.Frozen.A1.Card_neutralConfig
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counting configurations with a prescribed word (lines 1291-1311)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

section Count

variable {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (e : Fin (wordLen m) ↪ α)

/-- The places `e` as a subtype. -/
noncomputable def placesEquiv : Fin (wordLen m) ≃ {x : α // ∃ i, e i = x} := Equiv.ofInjective e e.injective

omit [Fintype α] [DecidableEq α] in
theorem placesEquiv_apply (i : Fin (wordLen m)) : (placesEquiv e i : α) = e i := rfl

open Classical in
/-- The configuration with the word `w_m(s)` at the places `e` and `g` at the other sites. -/
noncomputable def insertWord (s : SignVec m) (g : {x : α // ¬∃ i, e i = x} → Bool) : α → Bool :=
  fun x => if h : ∃ i, e i = x then word s ((placesEquiv e).symm ⟨x, h⟩) else g ⟨x, h⟩

omit [Fintype α] in
theorem insertWord_place (s : SignVec m) (g : {x : α // ¬∃ i, e i = x} → Bool) :
    (fun i => insertWord e s g (e i)) = word s := by
  funext i
  have h : ∃ k, e k = e i := ⟨i, rfl⟩
  have h2 : (placesEquiv e).symm ⟨e i, h⟩ = i := (placesEquiv e).symm_apply_apply i
  rw [insertWord, dite_eq_left h, h2]

omit [Fintype α] in
theorem insertWord_off (s : SignVec m) (g : {x : α // ¬∃ i, e i = x} → Bool) (x : {x : α // ¬∃ i, e i = x}) :
    insertWord e s g x = g x := by
  rw [insertWord, dite_eq_right x.2]

/-- Spin configurations on a set of sites `α` with a word at the places `e` are pairs of a sign vector and a configuration of the
other sites. -/
noncomputable def wordConfigEquiv : {f : α → Bool // ∃ s : SignVec m, (fun i => f (e i)) = word s} ≃
    SignVec m × ({x : α // ¬∃ i, e i = x} → Bool) where
  toFun p := (p.2.choose, fun x => p.1 x)
  invFun q := ⟨insertWord e q.1 q.2, q.1, insertWord_place e q.1 q.2⟩
  left_inv p := by
    refine Subtype.ext (funext fun x => ?_)
    by_cases h : ∃ i, e i = x
    · obtain ⟨i, rfl⟩ := h
      exact (congrFun (insertWord_place e _ _) i).trans (congrFun p.2.choose_spec i).symm
    · exact insertWord_off e _ _ ⟨x, h⟩
  right_inv q := by
    have h : ∃ s : SignVec m, (fun i => insertWord e q.1 q.2 (e i)) = word s := ⟨q.1, insertWord_place e q.1 q.2⟩
    exact Prod.ext (word_injective (h.choose_spec.symm.trans (insertWord_place e q.1 q.2)))
      (funext fun x => insertWord_off e q.1 q.2 x)

/-- The magnetization of a configuration with a word at the places `e` is that of the other sites. -/
theorem sum_spin_of_word {f : α → Bool} {s : SignVec m} (h : (fun i => f (e i)) = word s) :
    ∑ x, spin (f x) = ∑ x : {x : α // ¬∃ i, e i = x}, spin (f x) := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => ∃ i, e i = x) fun x => spin (f x)]
  have h1 : ∑ x : {x : α // ∃ i, e i = x}, spin (f x) = ∑ i, spin (f (e i)) :=
    ((placesEquiv e).sum_comp fun x : {x : α // ∃ i, e i = x} => spin (f x)).symm
  have h2 : ∑ i, spin (f (e i)) = 0 := by
    rw [← (magnetization_word s).1]
    exact Finset.sum_congr rfl fun i _ => by rw [← congrFun h i]
  rw [h1, h2, zero_add]

theorem card_off_word : Fintype.card {x : α // ¬∃ i, e i = x} = Fintype.card α - wordLen m := by
  classical
  rw [Fintype.card_subtype_compl]
  congr 1
  exact (Fintype.card_congr (placesEquiv e)).symm.trans (Fintype.card_fin _)

open Classical in
theorem card_word_config :
    Fintype.card {f : α → Bool // ∃ s : SignVec m, (fun i => f (e i)) = word s} =
      2 ^ m * 2 ^ (Fintype.card α - wordLen m) := by
  rw [Fintype.card_congr (wordConfigEquiv e), Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, card_off_word,
    Fintype.card_bool, Fintype.card_fin]

/-- The number of neutral configurations on a set of `N` sites, `N` even. -/
theorem card_neutral_fun (α : Type*) [Fintype α] [DecidableEq α] (hα : Even (Fintype.card α)) :
    Fintype.card {f : α → Bool // ∑ x, spin (f x) = 0} = (Fintype.card α).choose (Fintype.card α / 2) := by
  rw [← card_neutralConfig hα]
  let ε := Fintype.equivFin α
  refine Fintype.card_congr ((Equiv.arrowCongr ε (Equiv.refl Bool)).subtypeEquiv fun f => ?_)
  have : magnetization ((Equiv.arrowCongr ε (Equiv.refl Bool)) f) = ∑ x, spin (f x) := by
    unfold magnetization
    rw [← ε.sum_comp]
    exact Finset.sum_congr rfl fun x _ => by simp [Equiv.arrowCongr]
  rw [this]

open Classical in
/-- Lines 1302-1304: the number of neutral configurations with a word at the places `e` is `2^m binom(N-k, (N-k)/2)`. -/
theorem card_neutral_word_config (hα : Even (Fintype.card α)) :
    Fintype.card {f : α → Bool // (∃ s : SignVec m, (fun i => f (e i)) = word s) ∧ ∑ x, spin (f x) = 0} =
      2 ^ m * (Fintype.card α - wordLen m).choose ((Fintype.card α - wordLen m) / 2) := by
  have hk : Even (wordLen m) := ⟨2 * m + 5, by unfold wordLen; ring⟩
  have hle : wordLen m ≤ Fintype.card α := by simpa using Fintype.card_le_of_embedding e
  have hev : Even (Fintype.card {x : α // ¬∃ i, e i = x}) := by
    rw [card_off_word]; exact (Nat.even_sub hle).2 (iff_of_true hα hk)
  have h1 : Fintype.card {f : α → Bool // (∃ s : SignVec m, (fun i => f (e i)) = word s) ∧ ∑ x, spin (f x) = 0} =
      Fintype.card {p : {f : α → Bool // ∃ s : SignVec m, (fun i => f (e i)) = word s} // ∑ x, spin (p.1 x) = 0} :=
    (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm
  have h2 : Fintype.card {p : {f : α → Bool // ∃ s : SignVec m, (fun i => f (e i)) = word s} // ∑ x, spin (p.1 x) = 0} =
      Fintype.card {q : SignVec m × ({x : α // ¬∃ i, e i = x} → Bool) // ∑ x, spin (q.2 x) = 0} := by
    refine Fintype.card_congr ((wordConfigEquiv e).subtypeEquiv fun p => ?_)
    rw [sum_spin_of_word e p.2.choose_spec]
    rfl
  have h3 : Fintype.card {q : SignVec m × ({x : α // ¬∃ i, e i = x} → Bool) // ∑ x, spin (q.2 x) = 0} =
      Fintype.card (SignVec m × {g : {x : α // ¬∃ i, e i = x} → Bool // ∑ x, spin (g x) = 0}) :=
    Fintype.card_congr
      { toFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
        invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, h2, h3, Fintype.card_prod, card_neutral_fun _ hev, card_off_word, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

open Classical in
/-- Lines 1291-1295: on `N` spins the projection onto the configurations with a word at `k_m` prescribed places has rank
`2^m 2^(N-k)`. -/
theorem rank_word_projection :
    (diagonal fun f : α → Bool => if ∃ s : SignVec m, (fun i => f (e i)) = word s then (1 : ℂ) else 0).rank =
      2 ^ m * 2 ^ (Fintype.card α - wordLen m) := by
  rw [rank_diagonal, ← card_word_config e]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun f => ?_)
  simp

end Count

/-- Lines 1304-1308: the central binomial coefficients satisfy `4^l c_i i ≤ c_(i+l) (i+l)`, by telescoping
`c_(i+1)/c_i = 4 (2i+1)/(2i+2) ≥ 4 i/(i+1)`. -/
theorem centralBinom_telescope (i l : ℕ) :
    4 ^ l * (Nat.centralBinom i * i) ≤ Nat.centralBinom (i + l) * (i + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := Nat.succ_mul_centralBinom_succ (i + l)
    have e : i + (l + 1) = i + l + 1 := rfl
    calc 4 ^ (l + 1) * (Nat.centralBinom i * i) = 4 * (4 ^ l * (Nat.centralBinom i * i)) := by ring
      _ ≤ 4 * (Nat.centralBinom (i + l) * (i + l)) := Nat.mul_le_mul_left 4 ih
      _ ≤ 2 * (2 * (i + l) + 1) * Nat.centralBinom (i + l) := by nlinarith [Nat.zero_le (Nat.centralBinom (i + l))]
      _ = _ := by rw [e, mul_comm (Nat.centralBinom _), h]

/-- Lines 1302-1311: for `N`, `k` even and `N ≥ 2k` the fraction of neutral configurations of `N` spins with a word at `k`
prescribed places is `2^m binom(N-k,(N-k)/2)/binom(N,N/2) ≤ 2^(m-k) N/(N-k) ≤ 2^(m-k+1)`. (The numerator is
`card_neutral_word_config`.) -/
theorem neutral_word_fraction (m : ℕ) {N : ℕ} (hN : Even N) (hN2 : 2 * wordLen m ≤ N) :
    (2 : ℝ) ^ m * ((N - wordLen m).choose ((N - wordLen m) / 2) : ℝ) / (N.choose (N / 2) : ℝ) ≤
        2 ^ m / 2 ^ wordLen m * ((N : ℝ) / ((N : ℝ) - wordLen m)) ∧
      (2 : ℝ) ^ m / 2 ^ wordLen m * ((N : ℝ) / ((N : ℝ) - wordLen m)) ≤ 2 ^ m / 2 ^ wordLen m * 2 := by
  obtain ⟨M, rfl⟩ := hN
  have hk : wordLen m = 2 * (2 * m + 5) := by unfold wordLen; ring
  set l := 2 * m + 5 with hl
  rw [hk] at hN2 ⊢
  obtain ⟨i, rfl⟩ : ∃ i, M = i + l := ⟨M - l, by omega⟩
  have hi : l ≤ i := by omega
  have hl0 : 0 < l := by omega
  have e1 : i + l + (i + l) - 2 * l = 2 * i := by omega
  have e2 : i + l + (i + l) = 2 * (i + l) := by ring
  have e3 : (((i + l + (i + l) : ℕ) : ℝ) - ((2 * l : ℕ) : ℝ)) = 2 * i := by push_cast; ring
  rw [e1, e3, e2, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos,
    ← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose]
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hc : (0 : ℝ) < Nat.centralBinom (i + l) := by exact_mod_cast Nat.centralBinom_pos _
  have h := centralBinom_telescope i l
  have h' : (4 : ℝ) ^ l * (Nat.centralBinom i * i) ≤ Nat.centralBinom (i + l) * (i + l) := by exact_mod_cast h
  have hp : (2 : ℝ) ^ (2 * l) = 4 ^ l := by rw [pow_mul]; norm_num
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have h4 : (0 : ℝ) < 4 ^ l := by positivity
  constructor
  · rw [hp, div_mul_div_comm, div_le_div_iff₀ hc (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h' h2.le]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (l : ℝ) ≤ i := by exact_mod_cast hi
    linarith

end SpinCorrelations

end
