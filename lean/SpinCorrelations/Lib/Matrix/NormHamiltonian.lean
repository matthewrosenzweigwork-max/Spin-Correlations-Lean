module

public import SpinCorrelations.Lib.Chain.WellFormed
public import SpinCorrelations.Lib.Rot.Count
public import SpinCorrelations.Definitions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Order.Lattice

/-! The norm of `U†H_nU` (lines 406-407). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

/-- There are `n - j + 1` intervals of length `j` in the chain, `1 ≤ j ≤ n`. -/
theorem card_intervals_len {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : (Finset.univ.filter fun I : Interval n => I.len = j).card = n - j + 1 := by
  have h1 := card_intervals_subset (Interval.ofStartLen (n := n) 0 n (by omega) (by omega)) hj (by rw [Interval.len_ofStartLen]; exact hjn)
  rw [Interval.len_ofStartLen] at h1
  rw [← h1]
  refine congrArg Finset.card (Finset.filter_congr fun I _ => ?_)
  refine ⟨fun h => ⟨h, fun x _ => ?_⟩, fun h => h.1⟩
  rw [Interval.mem_sites]
  simp only [Interval.ofStartLen]
  have := x.2
  omega

/-- Lines 406-407, for every interaction with `‖W_ℓ‖ ≤ 1` (for `mainW` this is `mainW_wellFormed`), every realization and every unitary `U`:
`‖U†H_nU‖ = ‖H_n‖ ≤ ∑_x h_x + ∑_{j=1}^n (n-j+1) γ^j ≤ n/(1-γ)`. -/
theorem norm_conj_hamiltonian_le {W : Interaction} (hW : ∀ ℓ, ‖W ℓ‖ ≤ 1) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (ω : Disorder n) {U : Op n}
    (hU : U ∈ unitaryGroup (Config n) ℂ) :
    ‖Uᴴ * hamiltonian W γ ω * U‖ = ‖hamiltonian W γ ω‖ ∧
      ‖hamiltonian W γ ω‖ ≤ ∑ x, field ω x + ∑ j ∈ Finset.Icc 1 n, ((n - j + 1 : ℕ) : ℝ) * γ ^ j ∧
      ∑ x, field ω x + ∑ j ∈ Finset.Icc 1 n, ((n - j + 1 : ℕ) : ℝ) * γ ^ j ≤ n / (1 - γ) := by
  have hf : ∀ x, 0 ≤ field ω x ∧ field ω x ≤ 1 := fun x => (ω (Sum.inl x)).2
  have ha : ∀ I, 0 ≤ amplitude ω I ∧ amplitude ω I ≤ 1 := fun I => (ω _).2
  refine ⟨?_, ?_, ?_⟩
  · rw [← star_eq_conjTranspose, CStarRing.norm_mul_mem_unitary _ hU, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]
  · unfold hamiltonian
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)) ((norm_sum_le _ _).trans ?_))
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hf x).1]
      exact mul_le_of_le_one_right (hf x).1 (norm_pauliZ_le x)
    · have h1 : ∀ I : Interval n, ‖((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len)‖ ≤ γ ^ I.len := fun I => by
        have h2 := mul_nonneg (pow_nonneg hγ.le I.len) (ha I).1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h2, Interval.place, norm_placeAt]
        exact (mul_le_of_le_one_right h2 (hW _)).trans (mul_le_of_le_one_right (pow_nonneg hγ.le _) (ha I).2)
      refine (Finset.sum_le_sum fun I _ => h1 I).trans (le_of_eq ?_)
      rw [← Finset.sum_fiberwise_of_maps_to (g := Interval.len) (t := Finset.Icc 1 n) fun I _ => Finset.mem_Icc.2 ⟨I.len_pos, I.len_le⟩]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
      rw [Finset.sum_congr rfl (g := fun _ => γ ^ j) fun I hI => by rw [(Finset.mem_filter.1 hI).2], Finset.sum_const, card_intervals_len hj1 hj2, nsmul_eq_mul]
  · have h0 : 0 < 1 - γ := by linarith
    have h1 : ∑ x, field ω x ≤ n := (Finset.sum_le_card_nsmul _ _ 1 fun x _ => (hf x).2).trans (by simp)
    have h2 : ∑ j ∈ Finset.Icc 1 n, ((n - j + 1 : ℕ) : ℝ) * γ ^ j ≤ n * ∑ j ∈ Finset.Icc 1 n, γ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ.le j)
      have := Finset.mem_Icc.1 hj
      exact_mod_cast (by omega : n - j + 1 ≤ n)
    have h3 : 1 + ∑ j ∈ Finset.Icc 1 n, γ ^ j ≤ (1 - γ)⁻¹ := by
      have h4 : 1 + ∑ j ∈ Finset.Icc 1 n, γ ^ j = ∑ j ∈ Finset.range (n + 1), γ ^ j := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => γ ^ j) 0 n 1]
        exact Finset.sum_congr (by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega) fun _ _ => rfl
      rw [h4, ← tsum_geometric_of_lt_one hγ.le hγ1]
      exact (summable_geometric_of_lt_one hγ.le hγ1).sum_le_tsum _ fun j _ => pow_nonneg hγ.le j
    calc _ ≤ (n : ℝ) + n * ∑ j ∈ Finset.Icc 1 n, γ ^ j := add_le_add h1 h2
      _ = n * (1 + ∑ j ∈ Finset.Icc 1 n, γ ^ j) := by ring
      _ ≤ n * (1 - γ)⁻¹ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
      _ = _ := (div_eq_mul_inv _ _).symm

end SpinCorrelations

end
