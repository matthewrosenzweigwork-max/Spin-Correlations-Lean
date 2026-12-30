module

public import SpinCorrelations.Lib.Prob.FastNumerics
public import SpinCorrelations.Lib.Prob.CloseLevels
public import SpinCorrelations.Lib.Prob.SimpleSpectrum
public import SpinCorrelations.Lib.Matrix.LevelPair
public import SpinCorrelations.Lib.Chain.WellFormed
public import SpinCorrelations.Definitions

/-! # Small spacings for the fast family (lines 1759-1764, 1779-1783) -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory

/-- `0 < T ≤ 1` for `T = γ^k w_k`. -/
theorem fast_T_bounds {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) : 0 < γ ^ k * fastWeight k ∧ γ ^ k * fastWeight k ≤ 1 :=
  ⟨mul_pos (pow_pos hγ k) (fastWeight_pos k),
    (mul_le_of_le_one_left (fastWeight_pos k).le (pow_le_one₀ hγ.le hγ1)).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos _).le))⟩

theorem fast_window_bounds {γ q : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 ≤ q * (γ ^ k * fastWeight k) / (4 * m) ∧ q * (γ ^ k * fastWeight k) / (4 * m) ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := fast_T_bounds hγ hγ1 k
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul hq1 h2 h1.le zero_le_one
  linarith

/-- Lines 1779-1780: lines 652-677 and 695-701 for the fast family with `T = γ^k w_k`, `m = j²`, `k = 4j² + 10`, `0 ≤ q < 1/4`. The matrix of the word term is `t V` with
`t = γ^k w_k ξ_I ≤ T`; given the amplitudes, the event `|v_i| ≤ qT/(4m)` has probability at least `(qT/(4m))^m`; on it, and for `ξ_I ≥ 1/4`, the hypothesis
`|s·v| ≤ q t` of the doublet lemma holds for all sign vectors. (The parameters `v` do not depend on the family, see `clEnergy_sub`.) -/
theorem fast_event {lam γ q : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 ≤ q) (hq4 : q < 1 / 4) {j n a : ℕ} (hj : 12 ≤ j)
    (h : a + wordLen (j ^ 2) ≤ n) :
    (∀ ξ : Interval n → unitInterval,
      ENNReal.ofReal ((q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) / (4 * (j ^ 2 : ℕ))) ^ (j ^ 2)) ≤
        fieldLaw n {f | ∀ i, |effField γ (Sum.elim f ξ : Disorder n) (j ^ 2) a h i| ≤
          q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) / (4 * (j ^ 2 : ℕ))}) ∧
    ∀ ω : Disorder n,
      (fastFamily lam).wordT γ ω j a h = γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2)) * wordAmplitude ω (j ^ 2) a h ∧
      (fastFamily lam).wordT γ ω j a h ≤ γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2)) ∧
      (1 / 4 ≤ wordAmplitude ω (j ^ 2) a h →
        (∀ i, |effField γ ω (j ^ 2) a h i| ≤ q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) / (4 * (j ^ 2 : ℕ))) →
        ∀ s, |signDot s (effField γ ω (j ^ 2) a h)| ≤ q * (fastFamily lam).wordT γ ω j a h) := by
  have hm : 1 ≤ j ^ 2 := by nlinarith
  obtain ⟨h0, h1⟩ := fast_window_bounds hγ (by linarith) hq (by linarith) hm (wordLen (j ^ 2))
  obtain ⟨hT0, -⟩ := fast_T_bounds hγ (by linarith) (wordLen (j ^ 2))
  refine ⟨fun ξ => (fieldEvent_one_bounds hγ.le hγ8 ξ (j ^ 2) a h h0 h1).1, fun ω => ?_⟩
  have e : (fastFamily lam).wordT γ ω j a h = γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2)) * wordAmplitude ω (j ^ 2) a h := rfl
  have hξ : wordAmplitude ω (j ^ 2) a h ≤ 1 := (ω (Sum.inr _)).2.2
  refine ⟨e, by rw [e]; exact mul_le_of_le_one_right hT0.le hξ, fun h4 hv s => ?_⟩
  have h5 := abs_signDot_le_of_field_event (t := (fastFamily lam).wordT γ ω j a h) hq hT0.le hv (by rw [e]; nlinarith) s
  exact h5.1.trans h5.2

/-- Lines 1780-1782, with `n₀ = 4096`: for `j = ⌈log₂ n⌉` one has `j ≥ 12`, `k = 4j² + 10 ≤ n`, every bridge with an end of length `k` has length
`k + r > n` (its distance is `r ≥ 2^j ≥ n`), and `D = 2^{j²-1} ≥ n/2`. -/
theorem fast_word_fits {n : ℕ} (hn : 4096 ≤ n) :
    12 ≤ Nat.clog 2 n ∧ 0 + wordLen (Nat.clog 2 n ^ 2) ≤ n ∧ n ≤ 2 ^ Nat.clog 2 n ∧
      (∀ (lam : ℝ) (r : ℕ), r ∈ (fastFamily lam).dist (Nat.clog 2 n) → n < wordLen (Nat.clog 2 n ^ 2) + r) ∧
      n ≤ 2 * 2 ^ (Nat.clog 2 n ^ 2 - 1) := by
  set j := Nat.clog 2 n with hj
  have h1 : n ≤ 2 ^ j := Nat.le_pow_clog one_lt_two n
  have h12 : 12 ≤ j := by
    by_contra hc
    have : 2 ^ j ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : 2 ^ (j - 1) < n := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
  have h3 : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h4 := (three_wordLen_sq_le_two_pow h12).1
  have h5 : 1 ≤ wordLen (j ^ 2) := by unfold wordLen; omega
  refine ⟨h12, by omega, h1, fun lam r hr => ?_, ?_⟩
  · have : 2 ^ j ≤ r := (Finset.mem_Ico.1 hr).1
    omega
  · rw [← pow_succ', Nat.sub_add_cancel (by nlinarith)]
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

/-- Lines 1782-1783: lines 719-736 and 753-756 for the fast family with `q = e^{-2a-4}`, `j = ⌈log₂ n⌉`, `n ≥ 4096`: `2Tq^D < e^{-an}` (so `g_n ≤ 2tq^D < e^{-an}` on the
event, by `hasCloseLevels_of_event`), and `P(g_n < e^{-an}) ≥ ½ (qT/(4m))^m`; the same in the neutral sector for even `n`. -/
theorem fast_gap_prob (lam : ℝ) {γ a : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ha : 0 < a) {n : ℕ} (hn : 4096 ≤ n) :
    let j := Nat.clog 2 n
    let T := γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))
    2 * (T * Real.exp (-2 * a - 4) ^ 2 ^ (j ^ 2 - 1)) < Real.exp (-(a * n)) ∧
      1 / 2 * (Real.exp (-2 * a - 4) * T / (4 * (j ^ 2 : ℕ))) ^ (j ^ 2) ≤
        (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < Real.exp (-(a * n))} ∧
      (Even n → 1 / 2 * (Real.exp (-2 * a - 4) * T / (4 * (j ^ 2 : ℕ))) ^ (j ^ 2) ≤
        (disorderMeasure n).real {ω | gap (neutralPart (hamiltonian (fastW lam) γ ω)) < Real.exp (-(a * n))}) := by
  intro j T
  obtain ⟨h12, hfit, hn2, -, hD⟩ := fast_word_fits hn
  have hT1 : T ≤ 1 := (fast_T_bounds hγ (by linarith) _).2
  have hδ : 2 * (T * Real.exp (-2 * a - 4) ^ 2 ^ (j ^ 2 - 1)) < Real.exp (-(a * n)) := by
    obtain ⟨h1, h2⟩ := two_mul_pow_lt_exp ha hT1 (n := n) (D := 2 ^ (j ^ 2 - 1)) (by omega) hD
    rw [← neg_mul]; exact h1.trans_lt h2
  have key := fun ρ₀ => half_mul_pow_le_prob_closeLevels (fastFamily lam) (j := j) h12 (a := 0) hfit hn2 hγ hγ8
    (q := Real.exp (-2 * a - 4)) (δ := Real.exp (-(a * n))) (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) hδ ρ₀
  rw [fastW_eq]
  refine ⟨hδ, (key fun _ => false).1, fun he => ?_⟩
  obtain ⟨ρ₀, h⟩ := exists_restMag_eq_zero (m := (fastFamily lam).size j) hfit he
  have k2 := (key ρ₀).2
  rw [h] at k2
  exact k2.trans (measureReal_mono fun ω hω => HasCloseLevels.gap_lt hω)

theorem clog_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) : ((Nat.clog 2 n : ℕ) : ℝ) ≤ Real.logb 2 n + 1 := by
  have e : ⌈Real.logb 2 (n : ℝ)⌉₊ = Nat.clog 2 n := by exact_mod_cast Real.natCeil_logb_natCast 2 n
  rw [← e]
  exact (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by exact_mod_cast hn))).le

/-- Lines 1759-1764, 1819-1821: the bound `exp(-exp(C (log log n)²))`, `C > 4`, for the probability of a spacing below `e^{-an}`; `n₀` depends on `C`, `a`, `γ` only. -/
theorem fastW_small_gap_aux {C a γ : ℝ} (hC : 4 < C) (ha : 0 < a) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ,
      Real.exp (-Real.exp (C * Real.log (Real.log n) ^ 2)) ≤
          (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < Real.exp (-(a * n))} ∧
        (Even n → Real.exp (-Real.exp (C * Real.log (Real.log n) ^ 2)) ≤
          (disorderMeasure n).real {ω | gap (neutralPart (hamiltonian (fastW lam) γ ω)) < Real.exp (-(a * n))}) := by
  obtain ⟨s₀, hs⟩ := fast_double_log hC (Real.exp (-2 * a - 4)) γ
  obtain ⟨N, hN⟩ := exists_nat_ge s₀
  refine ⟨max N 4096, fun n hn lam => ?_⟩
  have hn1 : 4096 ≤ n := (le_max_right _ _).trans hn
  have hn2 : s₀ ≤ n := hN.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  obtain ⟨h12, -⟩ := fast_word_fits hn1
  obtain ⟨-, h1, h2⟩ := fast_gap_prob lam hγ hγ8 ha hn1
  have h3 := hs n hn2 (Nat.clog 2 n) (by omega) (clog_le_logb_add_one (by omega))
  have h4 := (fast_lower_bounds (q := Real.exp (-2 * a - 4)) (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith)) hγ (by linarith)
    (m := Nat.clog 2 n ^ 2) (k := wordLen (Nat.clog 2 n ^ 2)) (by nlinarith) (by unfold wordLen; omega)).2
  have h5 := (Real.exp_le_exp.2 (neg_le_neg h3)).trans h4
  exact ⟨h5.trans h1, fun he => h5.trans (h2 he)⟩

/-- Lines 705-717: the spectrum is almost surely simple for the fast family, for all real `λ`, `γ` and all `n`. -/
theorem fast_ae_simple (lam γ : ℝ) (n : ℕ) : ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian (fastW lam) γ ω) :=
  ae_hasSimpleSpectrum_aux (fastW lam) γ n

end SpinCorrelations

end
