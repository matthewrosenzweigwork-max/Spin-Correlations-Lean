module

public import SpinCorrelations.Lib.Chain.WellFormed
public import SpinCorrelations.Lib.Rot.Count
public import SpinCorrelations.Lib.Chain.TimeEvolution
public import SpinCorrelations.Definitions
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The size of the perturbation (lines 277-284, 628-637), and the model without interactions (lines 91-94) -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The interactions at `λ` and at zero differ by `λ` times the bridges. -/
theorem mainW_sub (lam : ℝ) (ℓ : ℕ) : mainW lam ℓ - mainW 0 ℓ = (lam : ℂ) • (mainFamily lam).bridgeSum ℓ := by
  rw [mainW_eq, mainW_eq, WordFamily.toW_eq, WordFamily.toW_eq]
  have h1 : (mainFamily 0).wordSum ℓ = (mainFamily lam).wordSum ℓ := rfl
  have h2 : (mainFamily 0).wordWt ℓ = (mainFamily lam).wordWt ℓ := rfl
  have h3 : (mainFamily 0).bridgeWt ℓ = 0 := rfl
  have h4 : (mainFamily lam).bridgeWt ℓ = lam := rfl
  rw [h1, h2, h3, h4, Complex.ofReal_zero, zero_smul]
  abel

/-- `‖ΔΦ_F‖ ≤ λ γ^{|F|}`, and `ΔΦ_F = 0` for `|F| < 298` (lines 628-632). -/
theorem norm_deltaPhi_le {lam γ : ℝ} (h0 : 0 ≤ lam) (hγ : 0 ≤ γ) {n : ℕ} (ω : Disorder n) (I : Interval n) :
    ‖deltaPhi lam γ ω I‖ ≤ if 298 ≤ I.len then lam * γ ^ I.len else 0 := by
  have h1 : deltaPhi lam γ ω I =
      ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place ((lam : ℂ) • (mainFamily lam).bridgeSum I.len) := by
    rw [← mainW_sub]
    unfold deltaPhi Interval.place
    rw [placeAt_sub]
  rw [h1]
  split_ifs with h
  · have h3 : 0 ≤ amplitude ω I := (ω _).2.1
    have h4 : amplitude ω I ≤ 1 := (ω _).2.2
    have h5 := (mainFamily lam).norm_bridgeSum_le I.len
    have h6 := pow_nonneg hγ I.len
    rw [norm_smul, Interval.place, norm_placeAt, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
      Real.norm_of_nonneg (by positivity)]
    calc _ ≤ γ ^ I.len * 1 * (lam * 1) := by gcongr
      _ = _ := by ring
  · rw [mainFamily_bridgeSum_eq_zero lam (by omega), smul_zero, Interval.place, placeAt_zero, smul_zero, norm_zero]

/-- Lines 628-637: at most `ℓ` intervals of length `ℓ` contain `x`, and `‖ΔΦ_F‖ ≤ λ γ^{|F|}`, zero for `|F| < 298`; hence
(1.7). -/
theorem deltaPhi_bound_aux {lam γ b : ℝ} (h0 : 0 ≤ lam) (hγ : 0 < γ) (hbγ : Real.exp b * γ < 1) :
    Summable (fun ℓ : {ℓ : ℕ // 298 ≤ ℓ} => (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ)) ∧
      ∀ (n : ℕ) (ω : Disorder n) (x : Fin n),
        ∑ I : Interval n with x ∈ I.sites, Real.exp (b * I.len) * ‖deltaPhi lam γ ω I‖ ≤
          lam * ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ) := by
  set q := Real.exp b * γ with hq
  have hq0 : 0 < q := mul_pos (Real.exp_pos b) hγ
  have hs : Summable fun ℓ : ℕ => (ℓ : ℝ) * q ^ ℓ :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0.le])).summable
  refine ⟨hs.subtype _, fun n ω x => ?_⟩
  let f : ℕ → ℝ := fun ℓ => if 298 ≤ ℓ then lam * q ^ ℓ else 0
  have hf : ∀ ℓ, 0 ≤ f ℓ := fun ℓ => by
    simp only [f]; split_ifs
    · positivity
    · exact le_rfl
  have hf2 : ∀ ℓ : ℕ, (ℓ : ℝ) * f ℓ = lam * Set.indicator {ℓ : ℕ | 298 ≤ ℓ} (fun ℓ : ℕ => (ℓ : ℝ) * q ^ ℓ) ℓ := by
    intro ℓ
    by_cases h : 298 ≤ ℓ
    · rw [Set.indicator_of_mem (show ℓ ∈ {ℓ : ℕ | 298 ≤ ℓ} from h)]
      simp only [f, h, ite_true]; ring
    · rw [Set.indicator_of_notMem (show ℓ ∉ {ℓ : ℕ | 298 ≤ ℓ} from h)]
      simp only [f, h, ite_false, mul_zero]
  have hfs : Summable fun ℓ : ℕ => (ℓ : ℝ) * f ℓ := by
    simp only [hf2]
    exact (hs.indicator _).mul_left lam
  calc ∑ I : Interval n with x ∈ I.sites, Real.exp (b * I.len) * ‖deltaPhi lam γ ω I‖
      ≤ ∑ I : Interval n with x ∈ I.sites ∧ True, f I.len := by
        simp only [and_true]
        refine Finset.sum_le_sum fun I _ => ?_
        refine (mul_le_mul_of_nonneg_left (norm_deltaPhi_le h0 hγ.le ω I) (Real.exp_pos _).le).trans (le_of_eq ?_)
        simp only [f]
        split_ifs
        · rw [hq, mul_pow, mul_comm b, Real.exp_natCast_mul]; ring
        · exact mul_zero _
    _ ≤ ∑' ℓ : ℕ, (ℓ : ℝ) * f ℓ := sum_intervals_mem_le_tsum x (fun _ => True) hf hfs
    _ = lam * ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, (ℓ : ℝ) * q ^ (ℓ : ℕ) := by
        simp only [hf2]
        rw [tsum_mul_left, ← tsum_subtype]
        rfl

/-- Lines 93-94: without interactions `H_n` and every `Z_x` are diagonal, so they commute. -/
theorem commute_pauliZ_free (γ : ℝ) {n : ℕ} (ω : Disorder n) (x : Fin n) :
    Commute (pauliZ x) (hamiltonian freeW γ ω) := by
  have h : hamiltonian freeW γ ω = ∑ x, (field ω x : ℂ) • pauliZ x := by
    unfold hamiltonian freeW Interval.place
    simp only [placeAt_zero, smul_zero, Finset.sum_const_zero, add_zero]
  rw [h]
  exact Commute.sum_right _ _ _ fun y _ => (commute_diagonal _ _).smul_right _

end SpinCorrelations

end
