module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Comparison of exponentials of powers of logarithms with powers -/

@[expose] public section

namespace SpinCorrelations

open Filter Topology

/-- Lines 270-273. For `λ > 0`: `(log₂(1/λ) + 14)/3 ≤ r` if and only if `2^{14-3r} ≤ λ`. -/
theorem lam_window_iff_aux {lam : ℝ} (h0 : 0 < lam) (r : ℕ) :
    (Real.logb 2 (1 / lam) + 14) / 3 ≤ r ↔ (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam := by
  rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le one_lt_two h0, one_div, Real.logb_inv]
  push_cast
  constructor <;> intro h <;> linarith

/-- `K x² - c e^{αx} + B → -∞` for `c, α > 0`. -/
theorem tendsto_sq_sub_exp {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (K B : ℝ) :
    Tendsto (fun x : ℝ => K * x ^ 2 + B - c * Real.exp (α * x)) atTop atBot := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(α * x))) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 := (this.comp (tendsto_id.const_mul_atTop hα)).const_mul (α ^ 2)⁻¹
    simp only [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, id]
    field_simp
  have h3 : Tendsto (fun x : ℝ => Real.exp (-(α * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
  have h4 : Tendsto (fun x : ℝ => K * (x ^ 2 * Real.exp (-(α * x))) + B * Real.exp (-(α * x)) - c)
      atTop (𝓝 (-c)) := by
    simpa using ((h1.const_mul K).add (h3.const_mul B)).sub_const c
  have h5 : Tendsto (fun x : ℝ => Real.exp (α * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα)
  refine (h5.atTop_mul_neg (neg_lt_zero.2 hc) h4).congr fun x => ?_
  have : Real.exp (α * x) * Real.exp (-(α * x)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (K * x ^ 2 + B) * this

/-- Lines 287-288 and 330-333: `s^p e^{-K(log s)²} → 0` for `K > 0` and every `p`. -/
theorem tendsto_rpow_mul_exp_neg_log_sq_aux {K : ℝ} (hK : 0 < K) (p : ℝ) :
    Tendsto (fun s : ℝ => s ^ p * Real.exp (-(K * Real.log s ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x * (p - K * x)) atTop atBot :=
    tendsto_id.atTop_mul_atBot₀ (tendsto_atBot_add_const_left _ p
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hK)))
  refine ((Real.tendsto_exp_atBot.comp h1).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  simp only [Function.comp, Real.rpow_def_of_pos hs, ← Real.exp_add]
  congr 1; ring

/-- Lines 273-275. For all `C', c', α > 0` and every `K` there is `r₀` with
`C' e^{-c' r^α} < e^{-K(log r)²}` for `r ≥ r₀`; the paper has `K = 27(1 + |log γ|)`. -/
theorem stretched_lt_exp_log_sq (K : ℝ) {C' c' α : ℝ} (hC : 0 < C') (hc : 0 < c') (hα : 0 < α) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      C' * Real.exp (-(c' * (r : ℝ) ^ α)) < Real.exp (-(K * Real.log r ^ 2)) := by
  have h := ((tendsto_sq_sub_exp hα hc K (Real.log C')).comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 ((h.eventually (eventually_lt_atBot 0)).and (eventually_gt_atTop 0))
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hr₀ r hr
  have h2' : (0 : ℝ) < r := by exact_mod_cast h2
  simp only [Function.comp] at h1
  rw [mul_comm α, ← Real.rpow_def_of_pos h2'] at h1
  conv_lhs => rw [← Real.exp_log hC]
  rw [← Real.exp_add, Real.exp_lt_exp]
  linarith

/-- Lines 784-786: `e^{-an} = v^n` at `a = |log v|`. -/
theorem exp_neg_abs_log_mul {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (n : ℕ) :
    Real.exp (-(|Real.log v| * n)) = v ^ n := by
  rw [abs_of_neg (Real.log_neg hv hv1), neg_mul, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hv]

/-- `1 ≤ log n` for `n ≥ 129`. -/
theorem one_le_log {n : ℕ} (hn : 129 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h : (129 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.exp_one_lt_d9]

/-- Lines 784-786: the comparison of the exponents with `ν = c₄ = 1`. -/
theorem exponent_comparison (v γ : ℝ) {n : ℕ} (hn : 129 ≤ n) :
    |Real.log v| * (1 * (1 + 1 * Real.log n ^ 2)) ≤
      15 * (1 + |Real.log v| + |Real.log γ|) * Real.log n ^ 2 := by
  have h1 : 1 ≤ Real.log n ^ 2 := one_le_pow₀ (one_le_log hn)
  have h2 := abs_nonneg (Real.log v)
  have h3 := abs_nonneg (Real.log γ)
  nlinarith [mul_nonneg h2 (sub_nonneg.2 h1), mul_nonneg h3 (sq_nonneg (Real.log n))]

theorem single_scale_compatible_aux {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (γ : ℝ) {n : ℕ} (hn : 129 ≤ n) :
    Real.exp (-(15 * (1 + |Real.log v| + |Real.log γ|) * Real.log n ^ 2)) ≤
      v ^ ((1 : ℝ) * (1 + 1 * Real.log n ^ 2)) := by
  rw [Real.rpow_def_of_pos hv, Real.exp_le_exp]
  have := exponent_comparison v γ hn
  rw [abs_of_neg (Real.log_neg hv hv1)] at this ⊢
  linarith

/-- Lines 1765-1766: `e^{C(log log s)²} = o(s^α)` for all `C`, `α > 0`. -/
theorem tendsto_exp_loglog_sq_div_rpow_aux (C : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ => Real.exp (C * Real.log (Real.log s) ^ 2) / s ^ α) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (((tendsto_sq_sub_exp one_pos hα C 0).comp
    Real.tendsto_log_atTop).comp Real.tendsto_log_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with s hs
  have hs0 : 0 < s := by linarith
  simp only [Function.comp, one_mul, add_zero]
  rw [Real.exp_log (Real.log_pos hs), Real.exp_sub, Real.rpow_def_of_pos hs0, mul_comm α]

/-- Lines 1755-1758: `ℓ^p - e^{(log ℓ)²} → -∞` for every `p`. -/
theorem tendsto_rpow_sub_exp_log_sq (p : ℝ) :
    Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ p - Real.exp (Real.log ℓ ^ 2)) atTop atBot := by
  have key : Tendsto (fun x : ℝ => Real.exp (p * x) - Real.exp (x ^ 2)) atTop atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop)
    filter_upwards [eventually_ge_atTop (|p| + 2)] with x hx
    have hp := le_abs_self p
    have hp' := abs_nonneg p
    have h1 : Real.exp (p * x) ≤ Real.exp (x ^ 2 - x) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp x ≤ Real.exp (x ^ 2 - x) := Real.exp_le_exp.2 (by nlinarith)
    have h3 : 2 * Real.exp (x ^ 2 - x) ≤ Real.exp (x ^ 2) := by
      have : Real.exp (x ^ 2) = Real.exp (x ^ 2 - x) * Real.exp x := by rw [← Real.exp_add]; ring_nf
      rw [this, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
    simp only [Function.comp]; linarith
  refine ((key.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Real.rpow_def_of_pos this, mul_comm p]

end SpinCorrelations

end
