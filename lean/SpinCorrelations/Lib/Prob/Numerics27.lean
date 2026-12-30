module

public import SpinCorrelations.Lib.Prob.Numerics
public import SpinCorrelations.Definitions

/-! # The numerical estimates behind the constant 27 -/

@[expose] public section

namespace SpinCorrelations

/-- `(2k+8) log 2 + 2m(12 log 2 + log(4m) + (k+8)L) ≤ (25/2)(1+L)m²` for `m ≥ 8`, `k = 4m+10` (lines 1472-1474). -/
theorem exponent_le_quadratic_two {m : ℕ} (hm : 8 ≤ m) {L : ℝ} (hL : 0 ≤ L) :
    (2 * wordLen m + 8) * Real.log 2 + 2 * m * (12 * Real.log 2 + Real.log (4 * m) + (wordLen m + 8) * L) ≤
      25 / 2 * (1 + L) * m ^ 2 := by
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := log_four_mul_le hm
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have hk : (wordLen m : ℝ) = 4 * m + 10 := by simp [wordLen]
  rw [hk]
  have e : (2 * (4 * (m : ℝ) + 10) + 8) * Real.log 2 +
      2 * m * (12 * Real.log 2 + Real.log (4 * m) + (4 * m + 10 + 8) * L) =
      (32 * m + 28) * Real.log 2 + 2 * m * Real.log (4 * m) + (8 * m + 36) * m * L := by ring
  rw [e]
  have h3 : (32 * (m : ℝ) + 28) * Real.log 2 ≤ (32 * m + 28) * 0.7 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 2 * (m : ℝ) * Real.log (4 * m) ≤ 2 * m * (m / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : (8 * (m : ℝ) + 36) * m * L ≤ 25 / 2 * m ^ 2 * L :=
    mul_le_mul_of_nonneg_right (by nlinarith) hL
  nlinarith

/-- `(25/2) m² ≤ 27 (log r)²` for `2^m ≤ r` (line 1475). -/
theorem floor_log_sq_le {m r : ℕ} (hr : 2 ^ m ≤ r) : 25 / 2 * (m : ℝ) ^ 2 ≤ 27 * Real.log r ^ 2 := by
  have h2' := Real.log_two_gt_d9
  have h1 : (m : ℝ) * Real.log 2 ≤ Real.log r := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hr)
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : (0.4804 : ℝ) ≤ Real.log 2 ^ 2 := by nlinarith
  have h5 : 0 ≤ (m : ℝ) ^ 2 := by positivity
  rw [mul_pow] at h3
  nlinarith

/-- Lines 1469-1480. For `m ≥ 8`, `2^m ≤ r`, `k = 4m+10`, `q = 2^{-12}γ⁸`, `T = γ^k`, `0 < γ ≤ 1`:
`e^{-27(1+|log γ|)(log r)²} ≤ 2^{-2k-2} 2^{-6} (qT/(4m))^{2m}`. -/
theorem exp_neg_twentyseven_le {m r : ℕ} (hm : 8 ≤ m) (hr : 2 ^ m ≤ r) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2)) ≤
      (2 : ℝ)⁻¹ ^ (2 * wordLen m + 2) * ((2 : ℝ)⁻¹ ^ 6 * fieldWindow γ m ^ (2 * m)) := by
  have hm0 : (0 : ℝ) < m := by have : 0 < m := by omega
                               exact_mod_cast this
  have hL : |Real.log γ| = -Real.log γ := abs_of_nonpos (Real.log_nonpos hγ.le hγ1)
  have h1 := exponent_le_quadratic_two hm (abs_nonneg (Real.log γ))
  have h2 := mul_le_mul_of_nonneg_left (floor_log_sq_le hr) (show 0 ≤ 1 + |Real.log γ| by positivity)
  have hw : 0 < fieldWindow γ m := by unfold fieldWindow; positivity
  have hlog : Real.log (fieldWindow γ m) =
      -(12 * Real.log 2 + Real.log (4 * m) + (wordLen m + 8) * |Real.log γ|) := by
    unfold fieldWindow
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, hL]
    push_cast; ring
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, hlog, Real.log_inv]
  push_cast
  linarith

/-- `0 ≤ qT/(4m) ≤ 1/4` for `q = 2^{-12}γ⁸`, `T = γ^k`. -/
theorem fieldWindow_bounds {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (m : ℕ) : 0 ≤ fieldWindow γ m ∧ fieldWindow γ m ≤ 1 / 4 := by
  have h0 : 0 ≤ fieldWindow γ m := by unfold fieldWindow; positivity
  refine ⟨h0, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [fieldWindow]
  · have h1 : γ ^ 8 * γ ^ wordLen m ≤ 1 := by rw [← pow_add]; exact pow_le_one₀ hγ.le hγ1
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    unfold fieldWindow
    rw [div_le_iff₀ (by positivity), mul_assoc]
    have h2 : (0 : ℝ) ≤ γ ^ 8 * γ ^ wordLen m := by positivity
    norm_num
    nlinarith

end SpinCorrelations

end
