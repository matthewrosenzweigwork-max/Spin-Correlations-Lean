module

public import SpinCorrelations.Frozen.C3.Tendsto_exp_loglog_sq_div_rpow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A lower bound `exp(-exp(C (log log n)²))` excludes stretched exponential upper bounds (lines 1764-1766) -/

@[expose] public section

namespace SpinCorrelations

open Filter Topology

/-- If `P(n) ≥ exp(-exp(C (log log n)²))` for all large `n`, then no bound `P(n) ≤ C' e^{-c' n^α}` with `c', α > 0` holds. -/
theorem not_stretched_of_lower {C : ℝ} (hC : 0 < C) {P : ℕ → ℝ} {n₀ : ℕ}
    (hP : ∀ n, n₀ ≤ n → Real.exp (-Real.exp (C * Real.log (Real.log n) ^ 2)) ≤ P n) :
    ¬∃ C' c' α : ℝ, 0 < c' ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n → P n ≤ C' * Real.exp (-(c' * (n : ℝ) ^ α)) := by
  rintro ⟨C', c', α, hc, hα, h⟩
  have h1 := ((tendsto_exp_loglog_sq_div_rpow hC hα).comp tendsto_natCast_atTop_atTop).eventually_lt_const
    (show (0 : ℝ) < c' / 2 by positivity)
  have h2 : Tendsto (fun n : ℕ => Real.exp (c' / 2 * (n : ℝ) ^ α)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
  obtain ⟨n, ⟨h3, h4⟩, h5⟩ := ((h1.and (h2.eventually_gt_atTop C')).and
    (eventually_ge_atTop (max n₀ 1))).exists
  have hn1 : 1 ≤ n := (le_max_right _ _).trans h5
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 α
  simp only [Function.comp] at h3
  rw [div_lt_iff₀ hp] at h3
  have h6 := (hP n ((le_max_left _ _).trans h5)).trans (h n hn1)
  have h7 : Real.exp (-(c' / 2 * (n : ℝ) ^ α)) ≤ C' * Real.exp (-(c' * (n : ℝ) ^ α)) :=
    (Real.exp_le_exp.2 (neg_le_neg h3.le)).trans h6
  have h8 : Real.exp (-(c' / 2 * (n : ℝ) ^ α)) =
      Real.exp (c' / 2 * (n : ℝ) ^ α) * Real.exp (-(c' * (n : ℝ) ^ α)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h8] at h7
  exact absurd (le_of_mul_le_mul_right h7 (Real.exp_pos _)) (not_le.2 h4)

/-- Lines 257-261, 1764-1765: if for every `a > 0` no stretched exponential bound holds for the probabilities `P(n, e^{-an})`, then no bound
`P(n, ε) ≤ C₀^n ε^ν` with `ν > 0` holds. The sign of `C₀` is not restricted. -/
theorem not_lla_bound_of_not_stretched {P : ℕ → ℝ → ℝ}
    (h : ∀ a : ℝ, 0 < a → ¬∃ C' c' α : ℝ, 0 < c' ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
      P n (Real.exp (-(a * n))) ≤ C' * Real.exp (-(c' * (n : ℝ) ^ α))) :
    ¬∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → P n ε ≤ C₀ ^ n * ε ^ ν := by
  rintro ⟨C₀, ν, hν, hb⟩
  set M := max |C₀| 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM1
  refine h ((Real.log M + 1) / ν) (by positivity) ⟨1, 1, 1, one_pos, one_pos, fun n hn => ?_⟩
  refine (hb n hn _ (Real.exp_pos _)).trans ?_
  have h1 : C₀ ^ n ≤ Real.exp (n * Real.log M) := by
    rw [Real.exp_natCast_mul, Real.exp_log hM0]
    calc C₀ ^ n ≤ |C₀ ^ n| := le_abs_self _
      _ = |C₀| ^ n := abs_pow _ _
      _ ≤ M ^ n := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n
  have h2 : Real.exp (-((Real.log M + 1) / ν * n)) ^ ν = Real.exp (-((Real.log M + 1) * n)) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  rw [h2]
  calc _ ≤ Real.exp (n * Real.log M) * Real.exp (-((Real.log M + 1) * n)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, one_mul, one_mul, Real.rpow_one]; congr 1; ring

end SpinCorrelations

end
