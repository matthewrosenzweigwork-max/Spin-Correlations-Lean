module

public import SpinCorrelations.Lib.Chain.UnboundedRange
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The properties of the families listed in the theorem (lines 223-229, 1746-1750, 1774-1778)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Two word families with the same words, distances and word weights, whose bridge weights are `λ b_ℓ`: the interaction is affine in
`λ`. -/
theorem WordFamily.toW_affine {F₀ F₁ F : WordFamily} {lam : ℝ}
    (hw₀ : F₀.wordSum = F.wordSum) (hw₁ : F₁.wordSum = F.wordSum) (hb₁ : F₁.bridgeSum = F.bridgeSum)
    (h₀ : F₀.wordWt = F.wordWt) (h₁ : F₁.wordWt = F.wordWt) (hz : ∀ ℓ, F₀.bridgeWt ℓ = 0)
    (hl : ∀ ℓ, F.bridgeWt ℓ = lam * F₁.bridgeWt ℓ) (ℓ : ℕ) :
    F.toW ℓ = ((1 - lam : ℝ) : ℂ) • F₀.toW ℓ + (lam : ℂ) • F₁.toW ℓ := by
  rw [F.toW_eq, F₀.toW_eq, F₁.toW_eq, hw₀, hw₁, hb₁, h₀, h₁, hz, hl]
  push_cast
  module

theorem mainW_affine (lam : ℝ) (ℓ : ℕ) :
    mainW lam ℓ = ((1 - lam : ℝ) : ℂ) • mainW 0 ℓ + (lam : ℂ) • mainW 1 ℓ := by
  rw [mainW_eq, mainW_eq, mainW_eq]
  exact WordFamily.toW_affine (F₀ := mainFamily 0) (F₁ := mainFamily 1) (F := mainFamily lam) rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => (mul_one lam).symm) ℓ

theorem agreeW_affine (R : ℕ) (lam : ℝ) (ℓ : ℕ) :
    agreeW R lam ℓ = ((1 - lam : ℝ) : ℂ) • agreeW R 0 ℓ + (lam : ℂ) • agreeW R 1 ℓ := by
  rw [agreeW_eq, agreeW_eq, agreeW_eq]
  refine WordFamily.toW_affine (F₀ := agreeFamily R 0) (F₁ := agreeFamily R 1) (F := agreeFamily R lam) rfl rfl rfl rfl rfl (fun ℓ => ?_) (fun ℓ => ?_) ℓ
  · exact ite_self (0 : ℝ)
  · change (if ℓ ≤ R then (0 : ℝ) else lam) = lam * if ℓ ≤ R then 0 else 1
    split_ifs <;> simp

theorem fastW_affine (lam : ℝ) (ℓ : ℕ) :
    fastW lam ℓ = ((1 - lam : ℝ) : ℂ) • fastW 0 ℓ + (lam : ℂ) • fastW 1 ℓ := by
  rw [fastW_eq, fastW_eq, fastW_eq]
  refine WordFamily.toW_affine (F₀ := fastFamily 0) (F₁ := fastFamily 1) (F := fastFamily lam) rfl rfl rfl rfl rfl (fun ℓ => ?_) (fun ℓ => ?_) ℓ
  · exact mul_zero _
  · change fastWeight ℓ * lam = lam * (fastWeight ℓ * 1)
    ring

theorem agreeW_zero (R ℓ : ℕ) : agreeW R 0 ℓ = mainW 0 ℓ := by
  rw [agreeW_eq, mainW_eq]
  exact congrArg (fun b => (allWords b).toW ℓ) (funext fun _ => ite_self (0 : ℝ))

/-- Lines 1836-1840: `W_ℓ(λ)` of the fast family is not zero at `ℓ = 4 j² + 10`, `j ≥ 12`, for every real `λ`; it
acts there on all sites, see `WordFamily.supportedIn_eq_univ`. -/
theorem fastW_ne_zero (lam : ℝ) {j : ℕ} (hj : 12 ≤ j) :
    fastW lam (4 * j ^ 2 + 10) ≠ 0 ∧
      ∀ S : Finset (Fin (4 * j ^ 2 + 10)), SupportedIn S (fastW lam (4 * j ^ 2 + 10)) → S = Finset.univ := by
  rw [fastW_eq]
  have h : ∀ S : Finset (Fin (4 * j ^ 2 + 10)), SupportedIn S ((fastFamily lam).toW (4 * j ^ 2 + 10)) →
      S = Finset.univ := fun S hS => (fastFamily lam).supportedIn_eq_univ (j := j) hj hS
  refine ⟨fun h0 => ?_, h⟩
  have h1 := h ∅ (h0 ▸ SupportedIn.zero)
  exact absurd (h1 ▸ Finset.mem_univ (⟨0, by omega⟩ : Fin (4 * j ^ 2 + 10))) (Finset.notMem_empty _)

/-- Lines 1774-1778: for `0 ≤ λ ≤ 1` and `ℓ > 2` the norm of `W_ℓ(λ)` of the fast family is at most `w_ℓ`, and `0 < w_ℓ < 1`. The two
rules may meet at one length; they act on orthogonal subspaces. -/
theorem norm_fastW_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ℓ : ℕ} (hℓ : 2 < ℓ) :
    ‖fastW lam ℓ‖ ≤ fastWeight ℓ ∧ 0 < fastWeight ℓ ∧ fastWeight ℓ < 1 := by
  have hp : 0 < fastWeight ℓ := Real.exp_pos _
  refine ⟨?_, hp, Real.exp_lt_one_iff.2 (neg_lt_zero.2 (Real.exp_pos _))⟩
  -- the family with the same rules and word weight one
  let F := fastFamily lam
  have hcl : clW ℓ = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 3 := ⟨ℓ - 3, by omega⟩
    rfl
  have hA : IsSelfAdjoint (F.wordSum ℓ) := (F.wordSum_isRealSymm ℓ).isHermitian
  have hB : IsSelfAdjoint ((lam : ℂ) • F.bridgeSum ℓ) := ((F.bridgeSum_isRealSymm ℓ).smul _).isHermitian
  have h2 : fastW lam ℓ = (fastWeight ℓ : ℂ) • (F.wordSum ℓ + (lam : ℂ) • F.bridgeSum ℓ) := by
    rw [fastW_eq, WordFamily.toW_eq, hcl, zero_add, smul_add, smul_smul]
    congr 2
    change ((fastWeight ℓ * lam : ℝ) : ℂ) = _
    push_cast; rfl
  have h3 : ‖F.wordSum ℓ + (lam : ℂ) • F.bridgeSum ℓ‖ ≤ 1 := by
    rw [hA.norm_add_eq_max hB]
    · refine max_le (F.norm_wordSum_le ℓ) ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (F.norm_bridgeSum_le ℓ)
    · rw [Matrix.mul_smul, F.wordSum_mul_bridgeSum, smul_zero]
  rw [h2, norm_smul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  exact mul_le_of_le_one_right hp.le h3

/-- `4 ⌈p log₂ n⌉ + 10 ≤ n` for all large `n` (lines 766-767). -/
theorem finer_spacing_admissible_aux {p : ℝ} (hp : 1 ≤ p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      129 ≤ n ∧ (n : ℝ) ≤ (n : ℝ) ^ p ∧ 4 * ⌈Real.logb 2 ((n : ℝ) ^ p)⌉₊ + 10 ≤ n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 2 / (8 * p) := by positivity
  have h1 := (Real.isLittleO_log_id_atTop.bound hc).natCast_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max N 129, fun n hn => ?_⟩
  have hn1 : 129 ≤ n := (le_max_right _ _).trans hn
  have hn' : (129 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨hn1, ?_, ?_⟩
  · conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hp
  · have h2 := hN n ((le_max_left _ _).trans hn)
    simp only [id, Real.norm_eq_abs] at h2
    rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)] at h2
    have h3 : Real.logb 2 ((n : ℝ) ^ p) ≤ n / 8 := by
      rw [Real.logb, Real.log_rpow (by linarith), div_le_iff₀ hl2]
      calc p * Real.log n ≤ p * (Real.log 2 / (8 * p) * n) := by gcongr
        _ = n / 8 * Real.log 2 := by field_simp
    have h4 : 0 ≤ Real.logb 2 ((n : ℝ) ^ p) :=
      Real.logb_nonneg (by norm_num) (Real.one_le_rpow (by linarith) (by linarith))
    have h5 := Nat.ceil_lt_add_one h4
    have h6 : ((4 * ⌈Real.logb 2 ((n : ℝ) ^ p)⌉₊ + 10 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast h6

end SpinCorrelations

end
