module

public import SpinCorrelations.Lib.Chain.Bridge
public import SpinCorrelations.Definitions

/-!
# The terms of the Hamiltonian of a word family (lines 131-142, 604-616)

`H_n` is the sum of a diagonal operator (fields and Ising bonds), of multiples of the operators `V_I` and of multiples
of the bridges.
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

/-- The rules for the lengths one and two: `Z`, `Z ⊗ Z`. -/
def clW : Interaction
  | 0 => 0
  | 1 => pauliZ 0
  | 2 => pauliZ 0 * pauliZ 1
  | _ + 3 => 0

theorem clW_isDiagonal (ℓ : ℕ) : ∃ d : Config ℓ → ℝ, clW ℓ = diagonal fun σ => (d σ : ℂ) := by
  match ℓ with
  | 0 => exact ⟨0, by simp [clW]⟩
  | 1 => exact ⟨fun σ => (spin (σ 0) : ℝ), by simp [clW, pauliZ]⟩
  | 2 => exact ⟨fun σ => (spin (σ 0) : ℝ) * spin (σ 1), by simp [clW, pauliZ, diagonal_mul_diagonal]⟩
  | ℓ + 3 => exact ⟨0, by simp [clW]⟩

namespace WordFamily

variable (F : WordFamily)

theorem wordLen_size_ge {j : ℕ} (hj : F.j₀ ≤ j) : 42 ≤ wordLen (F.size j) := by
  have := F.size_ge j hj
  unfold wordLen
  omega

theorem dist_ge {j r : ℕ} (hj : F.j₀ ≤ j) (hr : r ∈ F.dist j) : 3 * wordLen (F.size j) ≤ r :=
  (F.room j hj).trans (Finset.mem_Ico.1 hr).1

/-- Rule 1 of all sizes at length `ℓ`. -/
noncomputable def wordSum (ℓ : ℕ) : Op ℓ := ∑ j ∈ Finset.Icc F.j₀ ℓ, wordTerm (F.size j) ℓ

/-- Rule 2 of all sizes at length `ℓ`. -/
noncomputable def bridgeSum (ℓ : ℕ) : Op ℓ := ∑ j ∈ Finset.Icc F.j₀ ℓ, bridgeTerm (F.size j) (F.dist j) ℓ

theorem wordSum_eq {j ℓ : ℕ} (hj : F.j₀ ≤ j) (h : ℓ = wordLen (F.size j)) :
    F.wordSum ℓ = wordTerm (F.size j) ℓ := by
  have h1 := F.le_size j hj
  unfold wordSum
  refine Finset.sum_eq_single_of_mem j (Finset.mem_Icc.2 ⟨hj, by unfold wordLen at h; omega⟩) fun i hi hij => ?_
  refine wordTerm_eq_zero fun hc => hij (F.size_inj i j (Finset.mem_Icc.1 hi).1 hj ?_)
  unfold wordLen at h hc
  omega

theorem wordSum_eq_zero {ℓ : ℕ} (h : ¬∃ j, F.j₀ ≤ j ∧ ℓ = wordLen (F.size j)) : F.wordSum ℓ = 0 :=
  Finset.sum_eq_zero fun j hj => wordTerm_eq_zero fun hc => h ⟨j, (Finset.mem_Icc.1 hj).1, hc⟩

theorem bridgeSum_eq {j r ℓ : ℕ} (hj : F.j₀ ≤ j) (hr : r ∈ F.dist j) (h : ℓ = wordLen (F.size j) + r) :
    F.bridgeSum ℓ = bridgeTerm (F.size j) (F.dist j) ℓ := by
  have h1 := F.le_size j hj
  unfold bridgeSum
  refine Finset.sum_eq_single_of_mem j (Finset.mem_Icc.2 ⟨hj, by unfold wordLen at h; omega⟩) fun i hi hij => ?_
  refine bridgeTerm_eq_zero fun ⟨s, hs, hc⟩ => hij ?_
  exact F.bridge_inj i j s r (Finset.mem_Icc.1 hi).1 hj hs hr (hc.symm.trans h)

theorem bridgeSum_eq_zero {ℓ : ℕ} (h : ¬∃ j r, F.j₀ ≤ j ∧ r ∈ F.dist j ∧ ℓ = wordLen (F.size j) + r) :
    F.bridgeSum ℓ = 0 :=
  Finset.sum_eq_zero fun j hj => bridgeTerm_eq_zero fun ⟨r, hr, hc⟩ =>
    h ⟨j, r, (Finset.mem_Icc.1 hj).1, hr, hc⟩

theorem toW_eq (ℓ : ℕ) : F.toW ℓ =
    clW ℓ + (F.wordWt ℓ : ℂ) • F.wordSum ℓ + (F.bridgeWt ℓ : ℂ) • F.bridgeSum ℓ := by
  by_cases h : ℓ < 3
  · have h1 : F.wordSum ℓ = 0 := F.wordSum_eq_zero fun ⟨j, hj, he⟩ => by
      have := F.wordLen_size_ge hj; omega
    have h2 : F.bridgeSum ℓ = 0 := F.bridgeSum_eq_zero fun ⟨j, r, hj, _, he⟩ => by
      have := F.wordLen_size_ge hj; omega
    rw [h1, h2, smul_zero, smul_zero, add_zero, add_zero]
    interval_cases ℓ <;> rfl
  · obtain ⟨ℓ, rfl⟩ : ∃ k, ℓ = k + 3 := ⟨ℓ - 3, by omega⟩
    rw [show clW (ℓ + 3) = 0 from rfl, zero_add]
    rfl

end WordFamily

/-- The field and Ising part `H_cl` of the Hamiltonian. -/
noncomputable def clOp (γ : ℝ) {n : ℕ} (ω : Disorder n) : Op n := hamiltonian clW γ ω

theorem clOp_isDiagonal (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    ∃ d : Config n → ℝ, clOp γ ω = diagonal fun σ => (d σ : ℂ) := by
  choose d hd using clW_isDiagonal
  refine ⟨fun σ => ∑ x, field ω x * spin (σ x) +
    ∑ I : Interval n, γ ^ I.len * amplitude ω I * d I.len (window I.first I.first_add_len_le σ), ?_⟩
  unfold clOp hamiltonian
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp [Matrix.sum_apply, Interval.place, hd, placeAt_diagonal, pauliZ]
  · simp [Matrix.sum_apply, Interval.place, hd, placeAt_diagonal, pauliZ, h]

namespace WordFamily

variable (F : WordFamily)

/-- The exact list of terms: `H_n = H_cl + ∑_I γ^{|I|} w_{|I|} ξ_I V_I + ∑_F γ^{|F|} b_{|F|} ξ_F (bridge on F)`, where the
summands for intervals of other lengths are zero, see `place_wordSum` and `place_bridgeSum`. -/
theorem hamiltonian_eq (γ : ℝ) {n : ℕ} (ω : Disorder n) : hamiltonian F.toW γ ω =
    clOp γ ω + ∑ I : Interval n, ((γ ^ I.len * F.wordWt I.len * amplitude ω I : ℝ) : ℂ) • I.place (F.wordSum I.len) +
      ∑ I : Interval n, ((γ ^ I.len * F.bridgeWt I.len * amplitude ω I : ℝ) : ℂ) • I.place (F.bridgeSum I.len) := by
  unfold clOp hamiltonian
  rw [add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [toW_eq]
  simp only [Interval.place, placeAt_add, placeAt_smul, smul_add, smul_smul]
  push_cast
  rw [add_assoc]
  congr 2 <;> congr 1 <;> ring

/-- The word term of an interval: `V_I`, or zero. -/
theorem place_wordSum {n : ℕ} (I : Interval n) : I.place (F.wordSum I.len) = 0 ∨
    ∃ (j : ℕ) (_ : F.j₀ ≤ j) (h : I.len = wordLen (F.size j)), I.place (F.wordSum I.len) =
      wordAt n (F.size j) I.first (h ▸ I.first_add_len_le) (opV (F.size j)) := by
  by_cases h : ∃ j, F.j₀ ≤ j ∧ I.len = wordLen (F.size j)
  · obtain ⟨j, hj, h⟩ := h
    exact Or.inr ⟨j, hj, h, by rw [F.wordSum_eq hj h, Interval.place, placeAt_wordTerm h]⟩
  · exact Or.inl (by rw [F.wordSum_eq_zero h, Interval.place, placeAt_zero])

/-- The bridge term of an interval: the bridge on its two ends, or zero. -/
theorem place_bridgeSum {n : ℕ} (I : Interval n) : I.place (F.bridgeSum I.len) = 0 ∨
    ∃ (j r : ℕ) (_ : F.j₀ ≤ j) (_ : r ∈ F.dist j) (h : I.len = wordLen (F.size j) + r),
      I.place (F.bridgeSum I.len) = bridgeAt n (F.size j) I.first (I.first + r)
        (by have := I.first_add_len_le; omega) (by have := I.first_add_len_le; omega) := by
  by_cases h : ∃ j r, F.j₀ ≤ j ∧ r ∈ F.dist j ∧ I.len = wordLen (F.size j) + r
  · obtain ⟨j, r, hj, hr, h⟩ := h
    exact Or.inr ⟨j, r, hj, hr, h, by rw [F.bridgeSum_eq hj hr h, Interval.place, placeAt_bridgeTerm hr h]⟩
  · exact Or.inl (by rw [F.bridgeSum_eq_zero h, Interval.place, placeAt_zero])

/-- A linear space of operators that contains all diagonal operators, all `V_I` and all bridges of the family contains the
Hamiltonian. -/
theorem hamiltonian_mem {n : ℕ} (S : Submodule ℂ (Op n)) (hd : ∀ d : Config n → ℂ, diagonal d ∈ S)
    (hw : ∀ (j a : ℕ) (h : a + wordLen (F.size j) ≤ n), F.j₀ ≤ j → wordAt n (F.size j) a h (opV (F.size j)) ∈ S)
    (hb : ∀ (j a r : ℕ) (ha : a + wordLen (F.size j) ≤ n) (hb : a + r + wordLen (F.size j) ≤ n), F.j₀ ≤ j →
      r ∈ F.dist j → bridgeAt n (F.size j) a (a + r) ha hb ∈ S) (γ : ℝ) (ω : Disorder n) :
    hamiltonian F.toW γ ω ∈ S := by
  rw [hamiltonian_eq]
  refine add_mem (add_mem ?_ (sum_mem fun I _ => S.smul_mem _ ?_)) (sum_mem fun I _ => S.smul_mem _ ?_)
  · obtain ⟨d, h⟩ := clOp_isDiagonal γ ω
    rw [h]
    exact hd _
  · rcases F.place_wordSum I with h | ⟨j, hj, h, he⟩
    · rw [h]; exact zero_mem _
    · rw [he]; exact hw _ _ _ hj
  · rcases F.place_bridgeSum I with h | ⟨j, r, hj, hr, h, he⟩
    · rw [h]; exact zero_mem _
    · rw [he]; exact hb _ _ _ _ _ hj hr

end WordFamily

end SpinCorrelations

end
