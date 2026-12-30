module

public import SpinCorrelations.Lib.Rot.MainObstruction
public import SpinCorrelations.Lib.Prob.FastNumerics

/-! The obstruction argument for the fast family, lines 1823-1834. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator ENNReal Topology

/-- Helper: (4.14) and `u ≤ T/16` for the fast family at all large distances, in the form used on the event (lines 1785-1810). -/
def FastPert (lam γ q : ℝ) : Prop :=
  ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    γ ^ r * (fastFamily lam).bridgeWt (wordLen (Nat.log 2 r ^ 2) + r) ≤ fastWeight (wordLen (Nat.log 2 r ^ 2)) / 16 ∧
      4 * fastWeight (wordLen (Nat.log 2 r ^ 2)) * q ^ (2 ^ (Nat.log 2 r ^ 2 - 1)) ≤
        q * (γ ^ r * (fastFamily lam).bridgeWt (wordLen (Nat.log 2 r ^ 2) + r))

/-- `r = n - 4⌈log₂ n⌉² - 10`, line 1824. -/
def fastDist (n : ℕ) : ℕ := n - 4 * Nat.clog 2 n ^ 2 - 10

/-- `k = 4j² + 10`, `j = ⌊log₂ r⌋`, line 1824. -/
def fastLen (n : ℕ) : ℕ := wordLen (Nat.log 2 (fastDist n) ^ 2)

/-- The bound `qT/(4m)`, `T = γ^k w_k`, on the fields. -/
noncomputable def fastWindow (q γ : ℝ) (j : ℕ) : ℝ :=
  q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) / (4 * (j ^ 2 : ℕ))

/-- The event `E_n` of the fast family; empty if the words do not fit. -/
noncomputable def fastEvent (q γ : ℝ) (n : ℕ) : Set (Disorder n) :=
  if h : 0 + (fastLen n + fastDist n) ≤ n then
    twoWordEvent γ (Nat.log 2 (fastDist n) ^ 2) 0 (fastDist n) h (fastWindow q γ (Nat.log 2 (fastDist n)))
  else ∅

/-- `f_n = exp(5 (log log n)²)`, line 1825. -/
noncomputable def fastRate (n : ℕ) : ℝ := Real.exp (5 * Real.log (Real.log n) ^ 2)

theorem quadratic_le_two_pow {j : ℕ} (hj : 12 ≤ j) : 8 * j ^ 2 + 20 ≤ 2 ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]; ring
    nlinarith

theorem log_fastDist_le (n : ℕ) : Nat.log 2 (fastDist n) ≤ Nat.clog 2 n :=
  (Nat.log_mono_right (by unfold fastDist; omega)).trans (Nat.log_le_clog 2 n)

/-- Positions for the fast family, line 1824: `n ≤ 2r`, `r + k ≤ n`, and `k + (n - r) ≤ 8⌈log₂ n⌉² + 20 = O((log n)²)`. -/
theorem fastDist_positions {n : ℕ} (hn : 4097 ≤ n) :
    n ≤ 2 * fastDist n ∧ fastDist n + fastLen n ≤ n ∧ fastLen n + (n - fastDist n) ≤ 8 * Nat.clog 2 n ^ 2 + 20 := by
  have h1 : 12 ≤ Nat.clog 2 n := by
    by_contra h
    have h2 := Nat.le_pow_clog one_lt_two n
    have h3 : 2 ^ Nat.clog 2 n ≤ 2 ^ 11 := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have h4 := quadratic_le_two_pow h1
  have h5 : 2 ^ (Nat.clog 2 n - 1) < n := by
    have := Nat.pow_pred_clog_lt_self 2 (x := n) (by omega)
    simpa [Nat.pred_eq_sub_one] using this
  have h6 := Nat.pow_le_pow_left (log_fastDist_le n) 2
  unfold fastLen wordLen
  generalize Nat.log 2 (fastDist n) ^ 2 = x at *
  unfold fastDist
  generalize Nat.clog 2 n ^ 2 = y at *
  omega

theorem fastWindow_mem {q γ : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 512) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {j : ℕ} (hj : 1 ≤ j) :
    0 < fastWindow q γ j ∧ fastWindow q γ j ≤ 1 / 4 := by
  have hw : 0 < fastWeight (wordLen (j ^ 2)) := (fastFamily 0).wordWt_pos _
  have hw1 : fastWeight (wordLen (j ^ 2)) ≤ 1 := (fastFamily 0).wordWt_le_one _
  have hj1 : (1 : ℝ) ≤ (j ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow 2 j hj
  have hk := pow_pos hγ (wordLen (j ^ 2))
  have hk1 : γ ^ wordLen (j ^ 2) ≤ 1 := pow_le_one₀ hγ.le hγ1
  refine ⟨by unfold fastWindow; positivity, ?_⟩
  unfold fastWindow
  rw [div_le_iff₀ (by positivity)]
  have h1 : q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) ≤ 1 / 512 * 1 :=
    mul_le_mul hq' (mul_le_one₀ hk1 hw.le hw1) (by positivity) (by norm_num)
  linarith

/-- For `log log n ≥ 1`: `3 log n ≤ f_n` and `(log n)² ≤ f_n`. -/
theorem log_le_fastRate {n : ℕ} (h : 1 ≤ Real.log (Real.log n)) (h0 : 0 < Real.log n) :
    3 * Real.log n ≤ fastRate n ∧ Real.log n ^ 2 ≤ fastRate n := by
  set y := Real.log (Real.log n) with hy
  have e : Real.log n = Real.exp y := (Real.exp_log h0).symm
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  constructor
  · rw [e]
    calc 3 * Real.exp y ≤ Real.exp 2 * Real.exp y := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (2 + y) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by rw [← hy]; nlinarith)
  · rw [e, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by rw [← hy]; push_cast; nlinarith)

/-- Lines 1823-1826: for `n ≥ n₁` the words fit, `P(E_n) ≥ e^{-f_n}` with `f_n = exp(5(log log n)²)`, almost surely on `E_n` some unit
eigenvector has `|Cov(J_{x_n}, J_{x_n+r})| ≥ 1/2`, and `E_n` uses no coordinate inside `D_n`. The premise is (4.14) for the fast family, lines 1785-1810. -/
theorem fastInput {lam γ q : ℝ} (h0 : 0 < lam) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 < q) (hq' : q ≤ 1 / 512)
    (hpert : FastPert lam γ q) :
    ∃ n₁ : ℕ, 4097 ≤ n₁ ∧ (∀ n, n₁ ≤ n → 1 ≤ Real.log (Real.log n) ∧ 1 ≤ Real.log n) ∧
      ObstructionInput (fastW lam) γ fastRate fastLen fastDist (fastEvent q γ) n₁ := by
  have hγ1 : γ ≤ 1 := by linarith
  obtain ⟨r₀, hr₀⟩ := hpert
  obtain ⟨s₀, hs₀⟩ := fast_double_log (C := 5) (by norm_num) q γ
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlog.eventually_ge_atTop 1).and (((Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop (R := ℝ).eventually_ge_atTop s₀)))
  have key (n : ℕ) (hn : max N (max (2 * r₀) 8192) ≤ n) :
      r₀ ≤ fastDist n ∧ 4096 ≤ fastDist n ∧ 0 + (fastLen n + fastDist n) ≤ n ∧ 12 ≤ Nat.log 2 (fastDist n) ∧ fastLen n ≤ fastDist n := by
    have h1 := fastDist_positions (n := n) (by omega)
    have h2 : 12 ≤ Nat.log 2 (fastDist n) := Nat.le_log_of_pow_le one_lt_two (by norm_num; omega)
    have h3 := (fastFamily lam).room _ h2
    have h4 := Nat.pow_log_le_self 2 (x := fastDist n) (by omega)
    have h5 : 3 * fastLen n ≤ 2 ^ Nat.log 2 (fastDist n) := h3
    exact ⟨by omega, by omega, by omega, h2, by omega⟩
  have hE (n : ℕ) (hn : max N (max (2 * r₀) 8192) ≤ n) : fastEvent q γ n = twoWordEvent γ (Nat.log 2 (fastDist n) ^ 2) 0 (fastDist n)
      (key n hn).2.2.1 (fastWindow q γ (Nat.log 2 (fastDist n))) := by
    unfold fastEvent
    exact dite_eq_left (key n hn).2.2.1
  have hk (n : ℕ) (hn : max N (max (2 * r₀) 8192) ≤ n) : 11 ≤ fastLen n := by
    have := Nat.pow_le_pow_left (key n hn).2.2.2.1 2
    unfold fastLen wordLen; omega
  refine ⟨max N (max (2 * r₀) 8192), by omega, fun n hn => ⟨(hN n (by omega)).2.1, (hN n (by omega)).1⟩, ?_⟩
  constructor
  · intro n hn
    have h1 := key n hn; have h2 := hk n hn
    omega
  · intro n hn
    have h1 := key n hn; have h2 := hk n hn
    omega
  · intro n hn
    rw [hE n hn]
    have h5 := (measurableSet_twoWordEvent_outside γ (key n hn).2.2.1 (fastWindow q γ (Nat.log 2 (fastDist n))) (key n hn).2.2.2.2).2
    have e : midSites n (0 + wordLen (Nat.log 2 (fastDist n) ^ 2)) (0 + fastDist n) 0 = midSites n (fastLen n) (fastDist n) 0 := by
      rw [Nat.zero_add, Nat.zero_add]; rfl
    rw [e] at h5
    exact h5
  · intro n hn
    obtain ⟨-, -, h3, h4, h5⟩ := key n hn
    have hw := fastWindow_mem hq hq' hγ hγ1 (j := Nat.log 2 (fastDist n)) (by omega)
    rw [hE n hn]
    refine le_trans ?_ (prob_twoWordEvent hγ.le hγ8 h5 h3 hw.1.le hw.2).1
    have h6 : (Nat.log 2 (fastDist n) : ℝ) ≤ Real.logb 2 n + 1 := by
      have h7 : (Nat.log 2 (fastDist n) : ℝ) ≤ Nat.log 2 n := by
        exact_mod_cast Nat.log_mono_right (by unfold fastDist; omega)
      have h8 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by exact_mod_cast Real.natLog_le_logb n 2
      linarith
    have h7 := hs₀ n (hN n (by omega)).2.2 _ (by omega) h6
    have h8 := (fast_lower_bounds hq (by linarith) hγ hγ1 (m := Nat.log 2 (fastDist n) ^ 2)
      (k := wordLen (Nat.log 2 (fastDist n) ^ 2)) (Nat.one_le_pow _ _ (by omega)) (by unfold wordLen; omega)).1
    refine (Real.exp_le_exp.2 (neg_le_neg h7)).trans (h8.trans ?_)
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (pow_nonneg hw.1.le _)) (pow_le_one₀ (by norm_num) (by norm_num))
  · intro n hn hx hx'
    obtain ⟨h1, h2, h3, h4, -⟩ := key n hn
    rw [hE n hn, fastW_eq]
    set r := fastDist n
    have hr1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hr2 : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self one_lt_two r
    refine (fastFamily lam).ae_exists_correlated (j := Nat.log 2 r) h4 ((fastFamily lam).le_size _ h4) (Finset.mem_Ico.2 ⟨hr1, hr2⟩) h3
      (fun ω hω => ?_) hx hx'
    exact (fastFamily lam).resonant_of_mem_twoWordEvent (j := Nat.log 2 r) h4 hγ h3 hq hq'
      (mul_pos ((fastFamily lam).wordWt_pos _) h0) (hr₀ r h1).1 (hr₀ r h1).2 rfl hω

variable {γ c α : ℝ}

/-- `h = ⌈A f_n^{1/α}⌉`, line 1826. -/
noncomputable def fastDeleted (α a : ℝ) (n : ℕ) : ℕ := ⌈a * fastRate n ^ (1 / α)⌉₊

theorem fastRate_rpow (α : ℝ) (n : ℕ) : fastRate n ^ (1 / α) = Real.exp (5 / α * Real.log (Real.log n) ^ 2) := by
  rw [fastRate, ← Real.exp_mul]; congr 1; ring

theorem le_fastDeleted_rpow {L a : ℝ} (hL : 0 ≤ L) (hα0 : 0 < α) (ha : 0 < a) (n : ℕ) :
    L * a ^ α * fastRate n ≤ L * (fastDeleted α a n : ℝ) ^ α := by
  have hf : 0 < fastRate n := Real.exp_pos _
  have h1 : (fastRate n ^ (1 / α)) ^ α = fastRate n := by
    rw [← Real.rpow_mul hf.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  calc L * a ^ α * fastRate n = L * (a * fastRate n ^ (1 / α)) ^ α := by rw [Real.mul_rpow ha.le (by positivity), h1]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hα0.le) hL

/-- Lines 1826-1832: with `h = ⌈A f_n^{1/α}⌉`, `P(X_n | E_n) ≤ n² γ^{c h^α} / P(E_n) ≤ exp(2 log n + (1 - c|log γ|A^α) f_n) ≤ e^{-f_n}`
when `c|log γ|A^α ≥ 3` and `log log n ≥ 1` (then `2 log n ≤ f_n`), for events with `P(E_n) ≥ e^{-f_n}` (`fastInput`). -/
theorem fast_intrusion_chain {W : Interaction} {E : ∀ n, Set (Disorder n)} {n₀ : ℕ} (hI : ObstructionInput W γ fastRate fastLen fastDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (hα0 : 0 < α) {a : ℝ} (ha : 0 < a) (hab : 3 ≤ c * |Real.log γ| * a ^ α) {n : ℕ} (hn : n₀ ≤ n)
    (hn1 : 1 ≤ n) (hll : 1 ≤ Real.log (Real.log n)) (hl : 1 ≤ Real.log n) {B : Interval n → Set (Disorder n)} (hB : CoverCondition γ α c B) :
    ((disorderMeasure n)[|E n]).real (intrusion B (midSites n (fastLen n) (fastDist n) 0) (midSites n (fastLen n) (fastDist n) (fastDeleted α a n))) ≤
        (n : ℝ) ^ 2 * γ ^ (c * (fastDeleted α a n : ℝ) ^ α) / (disorderMeasure n).real (E n) ∧
      (n : ℝ) ^ 2 * γ ^ (c * (fastDeleted α a n : ℝ) ^ α) / (disorderMeasure n).real (E n) ≤
        Real.exp (2 * Real.log n + (1 - c * |Real.log γ| * a ^ α) * fastRate n) ∧
      Real.exp (2 * Real.log n + (1 - c * |Real.log γ| * a ^ α) * fastRate n) ≤ Real.exp (-fastRate n) := by
  have h1 := cond_intrusion_le hn1 hγ hγ1 hc hα0.le hB (measurableSet_of_coordSigma (hI.measurable n hn)) (hI.prob n hn)
    (fastLen n) (fastDist n) (fastDeleted α a n)
  have h2 := le_fastDeleted_rpow (α := α) (L := c * |Real.log γ|) (by positivity) hα0 ha n
  have h3 := (log_le_fastRate hll (by linarith)).1
  have hf : 0 < fastRate n := Real.exp_pos _
  refine ⟨h1.1, h1.2.trans (Real.exp_le_exp.2 (by linarith)), Real.exp_le_exp.2 ?_⟩
  have h4 := mul_le_mul_of_nonneg_right hab hf.le
  linarith

/-- Lines 1832-1834: the obstruction bound for the fast family with the error `O(h) = O(exp((5/α)(log log n)²))`. The premise is (4.14) for the fast family, lines 1785-1810; that the error is `o(n)` is `fast_error_little_o`. -/
theorem fastW_obstruction_of_pert {lam q : ℝ} (h0 : 0 < lam) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 < q) (hq' : q ≤ 1 / 512)
    (hpert : FastPert lam γ q) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) {P : ℝ≥0∞} (hP : 0 < P) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
      (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
      CoverCondition γ α c B → IsMeasurableDiagonalization (fastW lam) γ U → TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (c * |Real.log γ| / 2 * ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n -
          K * Real.exp (5 / α * Real.log (Real.log n) ^ 2))) ≤ eLpNorm Cn P (disorderMeasure n) := by
  have hγ1 : γ < 1 := by linarith
  have hL := mul_pos hc (abs_log_pos hγ hγ1)
  obtain ⟨n₁, hn₁, hlarge, hI⟩ := fastInput h0 hγ hγ8 hq hq' hpert
  obtain ⟨a, ha, hab⟩ := exists_admissible (b := 0) hL hα0 le_rfl
  rw [zero_add] at hab
  refine hI.exists_constant hγ hγ1 hc hα0.le norm_opJAt (fastDeleted α a) (by omega) (fun n hn => ?_)
    (G := fun n => Real.exp (5 / α * Real.log (Real.log n) ^ 2)) (δ := 1) (K₀ := 95 + 2 * a) one_pos (fun n _ => ?_) (fun n hn => ?_) hP
  · obtain ⟨h1, h2⟩ := hlarge n hn
    have h3 := (log_le_fastRate h1 (by linarith)).1
    have h4 := le_fastDeleted_rpow (α := α) hL.le hα0 ha n
    have h6 : 0 < fastRate n := Real.exp_pos _
    have h5 := mul_le_mul_of_nonneg_right hab h6.le
    linarith
  · exact Real.one_le_exp (by positivity)
  · obtain ⟨h1, h2⟩ := hlarge n hn
    have h3 := (log_le_fastRate h1 (by linarith)).2
    have h4 := (fastDist_positions (n := n) (by omega)).2.2
    have h5 := clog_le_three_mul_log h2
    rw [← fastRate_rpow]
    set G := fastRate n ^ (1 / α)
    have hf1 : 1 ≤ fastRate n := Real.one_le_exp (by positivity)
    have hfG : fastRate n ≤ G := by
      calc fastRate n = fastRate n ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hf1 ((one_le_div hα0).2 hα1.le)
    have h6 : (fastDeleted α a n : ℝ) < a * G + 1 := Nat.ceil_lt_add_one (by positivity)
    have h7 : ((fastLen n + (n - fastDist n) : ℕ) : ℝ) ≤ 8 * (Nat.clog 2 n : ℝ) ^ 2 + 20 := by exact_mod_cast h4
    have h8 : (Nat.clog 2 n : ℝ) ^ 2 ≤ (3 * Real.log n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2
    have h9 : 0 < a * G := by positivity
    refine ⟨?_, by nlinarith⟩
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith

end SpinCorrelations
