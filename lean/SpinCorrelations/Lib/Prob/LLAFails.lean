module

public import SpinCorrelations.Lib.Prob.MainSpacing
public import SpinCorrelations.Lib.Prob.Asymptotics
public import SpinCorrelations.Definitions

/-! # Failure of limited level attraction, and of the weakened estimate, for the interaction `W(λ)` -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory Filter

/-- `(log n)² = o(n)`: `K (log n)² < c n` for large `n`. -/
theorem eventually_log_sq_lt (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, K * Real.log n ^ 2 < c * n := by
  have h := ((tendsto_sq_sub_exp one_pos hc K 0).comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_lt_atBot 0), eventually_gt_atTop 0] with n h1 h2
  have h3 : (0 : ℝ) < n := by exact_mod_cast h2
  simp only [Function.comp, one_mul, add_zero, Real.exp_log h3] at h1
  linarith

/-- The comparison in lines 257-260: for `aν > log C₀` the right-hand side of (1.2) at `ε = e^{-an}` is below the lower
bound (1.4), for large `n`. -/
theorem eventually_lla_bound_lt {C₀ ν a : ℝ} (hC : 0 < C₀) (ha : Real.log C₀ < a * ν) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, C₀ ^ n * Real.exp (-(a * n)) ^ ν < Real.exp (-(K * Real.log n ^ 2)) := by
  filter_upwards [eventually_log_sq_lt K (sub_pos.2 ha)] with n hn
  have h1 : C₀ ^ n = Real.exp (Real.log C₀ * n) := by rw [mul_comm, Real.exp_natCast_mul, Real.exp_log hC]
  rw [h1, ← Real.exp_mul, ← Real.exp_add, Real.exp_lt_exp]
  linarith

/-- Lines 257-261: for `aν > log C₀`, (1.2) at `ε = e^{-an}` is violated for all large `n`; the threshold
does not depend on `λ`. -/
theorem lla_fails_at_scale_aux {C₀ ν a γ : ℝ} (hC : 0 < C₀) (ha0 : 0 < a) (ha : Real.log C₀ < a * ν)
    (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, C₀ ^ n * Real.exp (-(a * n)) ^ ν <
      (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(a * n))} := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_lla_bound_lt hC ha (15 * (1 + a + |Real.log γ|)))
  refine ⟨max N 129, fun n hn lam => ?_⟩
  have hn' : 129 ≤ n := (le_max_right _ _).trans hn
  have hs : (129 : ℝ) ≤ n := by exact_mod_cast hn'
  exact (hN n ((le_max_left _ _).trans hn)).trans_le
    ((mainW_spacing_aux lam hγ hγ8 ha0.le hs le_rfl rfl (main_word_fits hn') fun _ => true).1.trans
      (measureReal_mono fun ω hω => lt_of_lt_of_le hω (exp_level_le a n)))

/-- Lines 67-69 and 253-262: the same in the neutral sector, `n` even. -/
theorem lla_neutral_fails_at_scale_aux {C₀ ν a γ : ℝ} (hC : 0 < C₀) (ha0 : 0 < a) (ha : Real.log C₀ < a * ν)
    (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n → ∀ lam : ℝ, C₀ ^ n * Real.exp (-(a * n)) ^ ν <
      (disorderMeasure n).real {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-(a * n))} := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_lla_bound_lt hC ha (15 * (1 + a + |Real.log γ|)))
  refine ⟨max N 129, fun n hn heven lam => ?_⟩
  have hn' : 129 ≤ n := (le_max_right _ _).trans hn
  have hs : (129 : ℝ) ≤ n := by exact_mod_cast hn'
  obtain ⟨ρ₀, h⟩ := exists_restMag_eq_zero (main_word_fits hn') heven
  have key := (mainW_spacing_aux lam hγ hγ8 ha0.le hs le_rfl rfl (main_word_fits hn') ρ₀).2
  rw [h] at key
  exact (hN n ((le_max_left _ _).trans hn)).trans_le (key.trans (measureReal_mono fun ω hω =>
    lt_of_lt_of_le (HasCloseLevels.gap_lt hω) (exp_level_le a n)))

/-- (1.2) fails for the whole chain (lines 257-261): for given `C₀` and `ν > 0` take `a` with `aν > log(|C₀| + 1)`. -/
theorem not_lla_bound_aux (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < ε} ≤ C₀ ^ n * ε ^ ν := by
  rintro ⟨C₀, ν, hν, h⟩
  have hC : 0 < |C₀| + 1 := by positivity
  have hlog : 0 ≤ Real.log (|C₀| + 1) := Real.log_nonneg (by linarith [abs_nonneg C₀])
  have ha : 0 < (Real.log (|C₀| + 1) + 1) / ν := by positivity
  obtain ⟨n₀, hn₀⟩ := lla_fails_at_scale_aux (ν := ν) hC ha (by rw [div_mul_cancel₀ _ hν.ne']; linarith) hγ hγ8
  have h1 := hn₀ (max n₀ 1) (le_max_left _ _) lam
  refine absurd ((h (max n₀ 1) (le_max_right _ _) _ (Real.exp_pos _)).trans ?_) (not_le.2 h1)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Real.exp_pos _).le _)
  calc C₀ ^ max n₀ 1 ≤ |C₀ ^ max n₀ 1| := le_abs_self _
    _ = |C₀| ^ max n₀ 1 := abs_pow _ _
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _

/-- `4⌈log₂ n²⌉ + 10 ≤ n` for large `n` (lines 766-767, 774). -/
theorem eventually_word_fits_sq : ∀ᶠ n : ℕ in atTop, 0 + wordLen ⌈Real.logb 2 ((n : ℝ) ^ 2)⌉₊ ≤ n := by
  have h := eventually_log_sq_lt (8 / Real.log 2) one_pos
  filter_upwards [h, eventually_ge_atTop (28 : ℕ), eventually_log_sq_lt (16 / Real.log 2) one_pos] with n h1 h2 h3
  have hl2 := Real.log_pos one_lt_two
  have hn : (28 : ℝ) ≤ n := by exact_mod_cast h2
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have h4 : Real.logb 2 ((n : ℝ) ^ 2) = 2 * Real.log n / Real.log 2 := by
    rw [Real.logb, Real.log_pow]; norm_num
  have h5 : 0 ≤ Real.logb 2 ((n : ℝ) ^ 2) := by rw [h4]; positivity
  have h6 := Nat.ceil_lt_add_one h5
  have h7 : 8 * Real.log n / Real.log 2 ≤ n / 2 := by
    have : 16 / Real.log 2 * Real.log n ≤ 16 / Real.log 2 * Real.log n ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have e : 8 * Real.log n / Real.log 2 = 16 / Real.log 2 * Real.log n / 2 := by ring
    rw [e]; linarith
  have h8 : ((4 * ⌈Real.logb 2 ((n : ℝ) ^ 2)⌉₊ + 10 : ℕ) : ℝ) ≤ n := by
    push_cast
    have e : 4 * (2 * Real.log n / Real.log 2) = 8 * Real.log n / Real.log 2 := by ring
    rw [h4] at h6 ⊢
    linarith
  unfold wordLen
  have := (Nat.cast_le (α := ℝ)).1 h8
  omega

/-- Lines 773-782. Take `s = n²` in (2.24) and `v = e^{-n}` in the proposed bound. Then
`60(1+|log γ|)(log n)² ≥ νn(1 + c₄(log n)²)` would hold for all large `n`, which is false. -/
theorem not_quasiPolynomial_aux (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ¬ QuasiPolynomialSpacingBound (mainW lam) γ := by
  rintro ⟨ν, c₄, v₀, hν, hc, hv0, hv1, h⟩
  have hev : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) < v₀ :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hv0))
  obtain ⟨n, h1, h2, h3, h4⟩ := (((eventually_log_sq_lt (60 * (1 + |Real.log γ|)) hν).and
    (eventually_word_fits_sq.and (hev.and (eventually_ge_atTop 129))))).exists
  have hn : (129 : ℝ) ≤ n := by exact_mod_cast h4
  have key := (mainW_spacing_aux lam hγ hγ8 le_rfl (s := (n : ℝ) ^ 2) (by nlinarith) (n := n) (by nlinarith)
    rfl h2 fun _ => true).1
  have hb := h n (by omega) (Real.exp (-(n : ℝ))) (Real.exp_pos _) h3.le
  have e1 : Real.exp (-(n : ℝ)) ^ n = Real.exp (-((0 + 1) * (n : ℝ) ^ 2)) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [e1] at hb
  have h5 := key.trans hb
  rw [← Real.exp_mul, Real.exp_le_exp, Real.log_pow] at h5
  push_cast at h5
  have h6 : 0 ≤ ν * n * (c₄ * Real.log n ^ 2) := by positivity
  nlinarith

end SpinCorrelations

end
