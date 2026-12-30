module

public import SpinCorrelations.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The numerical estimates behind the constant 15 -/

@[expose] public section

namespace SpinCorrelations

/-- `log(4m) ≤ m/2` for `m ≥ 8` (line 742). -/
theorem log_four_mul_le {m : ℕ} (hm : 8 ≤ m) : Real.log (4 * m) ≤ m / 2 := by
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (4 * m) = Real.log 32 + Real.log (m / 8) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h2 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m / 8 by positivity)
  have h4 := Real.log_two_lt_d9
  rw [h1, h2]
  linarith

/-- `k_m ≤ 21m/4` for `m ≥ 8` (line 742). -/
theorem wordLen_le_mul {m : ℕ} (hm : 8 ≤ m) : (wordLen m : ℝ) ≤ 21 * m / 4 := by
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  unfold wordLen; push_cast; linarith

/-- `m ≥ 8` and `m ≤ (8/7) log₂ s` for `m = ⌈log₂ s⌉`, `s ≥ 129` real (lines 723, 742). -/
theorem ceil_logb_bounds {s : ℝ} (hs : 129 ≤ s) :
    8 ≤ ⌈Real.logb 2 s⌉₊ ∧ (⌈Real.logb 2 s⌉₊ : ℝ) ≤ 8 / 7 * Real.logb 2 s := by
  have h7 : 7 < Real.logb 2 s := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
    norm_num; linarith
  constructor
  · exact Nat.lt_ceil.2 (by push_cast; exact h7)
  · have := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 s by linarith)
    linarith

/-- The middle line of the estimate at 743-748, for free `m ≥ 8`: with `L ≥ 0` for `|log γ|`,
`log 2 + m(2a + 4 + log(4m) + k_m L) ≤ (21/4)(1 + a + L) m²`. -/
theorem exponent_le_quadratic {m : ℕ} (hm : 8 ≤ m) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) :
    Real.log 2 + m * (2 * a + 4 + Real.log (4 * m) + wordLen m * L) ≤
      21 / 4 * (1 + a + L) * m ^ 2 := by
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := log_four_mul_le hm
  have h2 := mul_le_mul_of_nonneg_right (wordLen_le_mul hm) hL
  have h4 := Real.log_two_lt_d9
  have h5 : (m : ℝ) * (2 * a + 4 + Real.log (4 * m) + wordLen m * L) ≤
      m * (2 * a + 4 + m / 2 + 21 * m / 4 * L) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_nonneg ha (sub_nonneg.2 hm'), mul_nonneg ha (by positivity : (0 : ℝ) ≤ m),
    mul_nonneg (mul_nonneg ha (by positivity : (0 : ℝ) ≤ m)) (sub_nonneg.2 hm')]

/-- `(21/4) m² ≤ 15 (log s)²` for `m = ⌈log₂ s⌉`, `s ≥ 129` (line 748; `(21/4)(64/49)/(log 2)² < 15`). -/
theorem ceil_logb_sq_le {s : ℝ} (hs : 129 ≤ s) :
    21 / 4 * (⌈Real.logb 2 s⌉₊ : ℝ) ^ 2 ≤ 15 * Real.log s ^ 2 := by
  obtain ⟨-, h⟩ := ceil_logb_bounds hs
  have hl2 := Real.log_two_gt_d9
  have hls : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have h1 : (⌈Real.logb 2 s⌉₊ : ℝ) * Real.log 2 ≤ 8 / 7 * Real.log s := by
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ Real.log 2 by linarith)
    rwa [Real.logb, mul_assoc, div_mul_cancel₀ _ (by linarith)] at this
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow] at h2
  have h3 : (0.48 : ℝ) ≤ Real.log 2 ^ 2 := by nlinarith
  have h4 : (0 : ℝ) ≤ (⌈Real.logb 2 s⌉₊ : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- Lines 742-750. For real `s ≥ 129`, `m = ⌈log₂ s⌉`, `a ≥ 0` and `0 < γ ≤ 1`, the probability
`½ (q γ^{k_m} / (4m))^m` with `q = e^{-2a-4}` is at least `exp(-15 (1 + a + |log γ|) (log s)²)`. -/
theorem exp_neg_fifteen_le {s a γ : ℝ} (hs : 129 ≤ s) (ha : 0 ≤ a) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ}
    (hm : m = ⌈Real.logb 2 s⌉₊) :
    Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log s ^ 2)) ≤
      1 / 2 * (Real.exp (-2 * a - 4) * γ ^ wordLen m / (4 * m)) ^ m := by
  have hm8 : 8 ≤ m := hm ▸ (ceil_logb_bounds hs).1
  have hm0 : (0 : ℝ) < m := by positivity
  have hL : |Real.log γ| = -Real.log γ := abs_of_nonpos (Real.log_nonpos hγ.le hγ1)
  have h1 := exponent_le_quadratic hm8 ha (abs_nonneg (Real.log γ))
  have h2 := ceil_logb_sq_le hs
  rw [← hm] at h2
  have h3 : 21 / 4 * (1 + a + |Real.log γ|) * (m : ℝ) ^ 2 ≤
      15 * (1 + a + |Real.log γ|) * Real.log s ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + a + |Real.log γ|)
    linarith
  have hx : 0 < Real.exp (-2 * a - 4) * γ ^ wordLen m / (4 * m) := by positivity
  have e1 : Real.log (Real.exp (-2 * a - 4) * γ ^ wordLen m / (4 * m)) =
      -2 * a - 4 + wordLen m * Real.log γ - Real.log (4 * m) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow]
  have e2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    e1, e2]
  rw [hL] at h1 h3 ⊢
  linarith

end SpinCorrelations

end
