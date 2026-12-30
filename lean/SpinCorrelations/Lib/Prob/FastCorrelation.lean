module

public import SpinCorrelations.Lib.Prob.FastSpacing
public import SpinCorrelations.Lib.Prob.FastBridge
public import SpinCorrelations.Lib.Prob.ResonantCount
public import SpinCorrelations.Lib.Matrix.Resonance
public import SpinCorrelations.Lib.Matrix.CorrelationBound

/-! # Correlations for the fast family (lines 1759-1767, 1785-1821) -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator

/-- Lines 1785-1788, for `j ≥ 12`, `2^j ≤ r < 2^{j+1}`, two words of length `k = 4j² + 10` at distance `r` in the chain, `N = n - 2k`:
`N ≥ r - k ≥ 2k`; at most `4·2^j` intervals are excluded; the excluded fraction is at most `2^{-2m-8} ≤ 1/2`, and at most `2^{-2m-7} ≤ 1/2` for the neutral
configurations, `m = j²`. -/
theorem fast_dimension (lam : ℝ) {j r n a : ℕ} (hj : 12 ≤ j) (hr : 2 ^ j ≤ r) (hr' : r < 2 ^ (j + 1)) (hF : a + (wordLen (j ^ 2) + r) ≤ n) :
    (r - wordLen (j ^ 2) ≤ n - 2 * wordLen (j ^ 2) ∧ 2 * wordLen (j ^ 2) ≤ r - wordLen (j ^ 2)) ∧
    ((fastFamily lam).excluded n j a (a + r)).card ≤ 4 * 2 ^ j ∧
    ((1 - (1 / 2 : ℝ) ^ (2 * j ^ 2 + 8)) * 2 ^ (n - 2 * wordLen (j ^ 2)) ≤ Fintype.card ((fastFamily lam).FreeRest n j a (a + r)) ∧
      2 ^ (n - 2 * wordLen (j ^ 2)) ≤ 2 * Fintype.card ((fastFamily lam).FreeRest n j a (a + r))) ∧
    (Even n → (1 - (1 / 2 : ℝ) ^ (2 * j ^ 2 + 7)) * ((n - 2 * wordLen (j ^ 2)).choose ((n - 2 * wordLen (j ^ 2)) / 2) : ℝ) ≤
        Nat.card {ρ : (fastFamily lam).FreeRest n j a (a + r) // restMag ρ.1 = 0} ∧
      (n - 2 * wordLen (j ^ 2)).choose ((n - 2 * wordLen (j ^ 2)) / 2) ≤
        2 * Nat.card {ρ : (fastFamily lam).FreeRest n j a (a + r) // restMag ρ.1 = 0}) := by
  have h1 := (three_wordLen_sq_le_two_pow hj).1
  have hex : (fastFamily lam).ex j ≤ (fastFamily lam).size j := by change j ≤ j ^ 2; nlinarith
  have hd : r ∈ (fastFamily lam).dist j := Finset.mem_Ico.2 ⟨hr, hr'⟩
  exact ⟨⟨by omega, by omega⟩, (fastFamily lam).card_excluded_le n j a (a + r), (fastFamily lam).card_freeRest_ge hj hex hd hF,
    (fastFamily lam).card_neutral_freeRest_ge hj hex hd hF⟩

/-- Lines 1808-1810, last part: for `0 < q ≤ 1/512` (the paper has `q = 2^{-12}γ⁸`) and all large `j`, on the event for two words the matrix `G` and the
projections `P_L`, `P_R` of the doublet lemma satisfy (4.14), `‖G - G_*‖/u ≤ 5q`; the threshold depends on `λ`, `γ`, `q` only. -/
theorem fast_comparison {lam γ q : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 < q) (hq' : q ≤ 1 / 512) :
    ∃ j₀ : ℕ, 12 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j → ∀ r : ℕ, 2 ^ j ≤ r → r < 2 ^ (j + 1) → ∀ (n a : ℕ) (hF : a + (wordLen (j ^ 2) + r) ≤ n),
      ∀ ω ∈ twoWordEvent γ (j ^ 2) a r hF (q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) / (4 * (j ^ 2 : ℕ))),
        let vL := effField γ ω (j ^ 2) a (by omega)
        let tL := (fastFamily lam).wordT γ ω j a (show a + wordLen (j ^ 2) ≤ n by omega)
        let vR := effField γ ω (j ^ 2) (a + r) (by omega)
        let tR := (fastFamily lam).wordT γ ω j (a + r) (show a + r + wordLen (j ^ 2) ≤ n by omega)
        let u := (fastFamily lam).bridgeU γ ω j a r hF
        ∃ PL PR, TwoWordData (j ^ 2) vL tL vR tR (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) q PL PR ∧ 0 < u ∧
          ‖opG₀ vL tL vR tR + (u : ℂ) • ketbra (omegaSign (j ^ 2)) (omegaSign (j ^ 2)) -
            gStar (opG₀ vL tL vR tR) (PL ⊗ₖ PR) u (omegaP (PL ⊗ₖ PR) (omegaSign (j ^ 2)))‖ / u ≤ 5 * q := by
  obtain ⟨j₀, h12, hp⟩ := fast_pert h0 hγ (show γ ≤ 1 by linarith) hq (show q < 1 by linarith) hq
  refine ⟨j₀, h12, fun j hj r hr hr' n a hF ω hω => ?_⟩
  intro vL tL vR tR u
  obtain ⟨⟨a1, ⟨a2, a3⟩, a4⟩, a5, a6⟩ := hω
  have hj12 : 12 ≤ j := h12.trans hj
  have hm : 1 ≤ j ^ 2 := by nlinarith
  have hk : 1 ≤ wordLen (j ^ 2) := by unfold wordLen; omega
  obtain ⟨hT, -⟩ := fast_T_bounds hγ (by linarith) (wordLen (j ^ 2))
  obtain ⟨eL, uL, sL⟩ := (fast_event (lam := lam) hγ hγ8 hq.le (by linarith) hj12 (show a + wordLen (j ^ 2) ≤ n by omega)).2 ω
  obtain ⟨eR, uR, sR⟩ := (fast_event (lam := lam) hγ hγ8 hq.le (by linarith) hj12 (show a + r + wordLen (j ^ 2) ≤ n by omega)).2 ω
  set T := γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2)) with hTd
  have hL : 3 / 4 * T ≤ tL ∧ tL ≤ T := ⟨by change _ ≤ (fastFamily lam).wordT γ ω j a _; rw [eL]; nlinarith, uL⟩
  have hR : 1 / 4 * T ≤ tR ∧ tR ≤ 3 / 8 * T := by
    change _ ≤ (fastFamily lam).wordT γ ω j (a + r) _ ∧ (fastFamily lam).wordT γ ω j (a + r) _ ≤ _
    rw [eR]; constructor <;> nlinarith
  obtain ⟨PL, PR, hD⟩ := TwoWordData.exists_data hm hT hq hq' hL hR (fun i _ _ => sL (by linarith) a5 _) (fun i _ _ => sR a2 a6 _)
  have hξ1 : amplitude ω (Interval.ofStartLen a (wordLen (j ^ 2) + r) (by omega) hF) ≤ 1 := (ω (Sum.inr _)).2.2
  have hu : u = lam * γ ^ (wordLen (j ^ 2) + r) * fastWeight (wordLen (j ^ 2) + r) *
      amplitude ω (Interval.ofStartLen a (wordLen (j ^ 2) + r) (by omega) hF) := by
    have e : u = γ ^ (wordLen (j ^ 2) + r) * (fastWeight (wordLen (j ^ 2) + r) * lam) *
        amplitude ω (Interval.ofStartLen a (wordLen (j ^ 2) + r) (by omega) hF) := rfl
    rw [e]; ring
  have hr2 : 2 ≤ r := (show 2 ≤ j by omega).trans (Nat.lt_two_pow_self.le.trans hr)
  have hs := (fast_bridge_sizes h0 h1 hγ hγ8 hk hr2 a4 hξ1).1
  rw [← hu] at hs
  have hu0 : 0 < u := lt_of_lt_of_le (by have := fastWeight_pos (wordLen (j ^ 2) + r); positivity) hs
  obtain ⟨c1, c2⟩ := hD.norm_sub_gStar_le hu0 (hp j hj r hr' u hs)
  exact ⟨PL, PR, hD, hu0, c1.trans c2⟩

/-- The resonant vector, for all large `j` and every realization in the event. -/
theorem fast_resonant {lam γ q : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 < q) (hq' : q ≤ 1 / 512) :
    ∃ j₀ : ℕ, 12 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j → ∀ r : ℕ, 2 ^ j ≤ r → r < 2 ^ (j + 1) → ∀ (n a : ℕ) (hF : a + (wordLen (j ^ 2) + r) ≤ n),
      ∀ ω ∈ twoWordEvent γ (j ^ 2) a r hF (q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) / (4 * (j ^ 2 : ℕ))),
        WordFamily.Resonant (opG (effField γ ω (j ^ 2) a (by omega)) ((fastFamily lam).wordT γ ω j a (show a + wordLen (j ^ 2) ≤ n by omega))
          (effField γ ω (j ^ 2) (a + r) (by omega)) ((fastFamily lam).wordT γ ω j (a + r) (show a + r + wordLen (j ^ 2) ≤ n by omega))
          ((fastFamily lam).bridgeU γ ω j a r hF)) := by
  obtain ⟨j₀, h12, hp⟩ := fast_pert h0 hγ (show γ ≤ 1 by linarith) hq (show q < 1 by linarith) hq
  refine ⟨j₀, h12, fun j hj r hr hr' n a hF ω hω => ?_⟩
  have hk : 1 ≤ wordLen (j ^ 2) := by unfold wordLen; omega
  have hr2 : 2 ≤ r := (show 2 ≤ j by omega).trans (Nat.lt_two_pow_self.le.trans hr)
  have hgk := pow_pos hγ (wordLen (j ^ 2))
  have hw := fastWeight_pos (wordLen (j ^ 2) + r)
  obtain ⟨b1, b2, b3⟩ := fast_bridge_sizes h0 h1 hγ hγ8 hk hr2 (ξ := 1) (by norm_num) le_rfl
  have b4 := hp j hj r hr' _ le_rfl
  refine (fastFamily lam).resonant_of_mem_twoWordEvent (j := j) (h12.trans hj) hγ hF hq hq' (mul_pos hw h0) ?_ ?_ rfl hω
  · change γ ^ r * (fastWeight (wordLen (j ^ 2) + r) * lam) ≤ fastWeight (wordLen (j ^ 2)) / 16
    refine le_of_mul_le_mul_left ?_ hgk
    have e := b2.trans b3
    rw [mul_one, pow_add] at e
    linarith
  · change 4 * fastWeight (wordLen (j ^ 2)) * q ^ (2 ^ (j ^ 2 - 1)) ≤ q * (γ ^ r * (fastWeight (wordLen (j ^ 2) + r) * lam))
    refine le_of_mul_le_mul_left ?_ hgk
    rw [pow_add] at b4
    linarith

/-- Lines 1785-1810, for fixed `0 < q ≤ 1/512` (the paper has `q = 2^{-12}γ⁸`) and all large `j`, with `T = γ^k w_k`, `m = j²`, `k = 4j² + 10`,
`2^j ≤ r < 2^{j+1}`: the event has probability at least `2^{-6} (qT/(4m))^{2m}`; for every realization in it the matrix `G` has a unit eigenvector with covariance of modulus at
least `1/2`, and if the spectrum is simple (almost surely, `fast_ae_simple`) the average over any eigenbasis, and for even `n` over any neutral eigenbasis, is at least `2^{-2k-2}`. -/
theorem fast_on_event {lam γ q : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 < q) (hq' : q ≤ 1 / 512) :
    ∃ j₀ : ℕ, 12 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j → ∀ r : ℕ, 2 ^ j ≤ r → r < 2 ^ (j + 1) → ∀ (n a : ℕ) (hF : a + (wordLen (j ^ 2) + r) ≤ n)
      (hx : a + 9 + 2 ≤ n) (x' : ℕ) (hx' : x' + 2 ≤ n), x' = a + r + 9 →
      (2 : ℝ)⁻¹ ^ 6 * (q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) / (4 * (j ^ 2 : ℕ))) ^ (2 * j ^ 2) ≤
        (disorderMeasure n).real
          (twoWordEvent γ (j ^ 2) a r hF (q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) / (4 * (j ^ 2 : ℕ)))) ∧
      ∀ ω ∈ twoWordEvent γ (j ^ 2) a r hF (q * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) / (4 * (j ^ 2 : ℕ))),
        WordFamily.Resonant (opG (effField γ ω (j ^ 2) a (by omega)) ((fastFamily lam).wordT γ ω j a (show a + wordLen (j ^ 2) ≤ n by omega))
          (effField γ ω (j ^ 2) (a + r) (by omega)) ((fastFamily lam).wordT γ ω j (a + r) (show a + r + wordLen (j ^ 2) ≤ n by omega))
          ((fastFamily lam).bridgeU γ ω j a r hF)) ∧
        (HasSimpleSpectrum (hamiltonian (fastW lam) γ ω) →
          (∀ ψ : Config n → Config n → ℂ, IsEigenbasis (hamiltonian (fastW lam) γ ω) ψ →
            (2 : ℝ)⁻¹ ^ (2 * wordLen (j ^ 2) + 2) ≤ avgAbsCov ψ (opJAt n (a + 9) hx) (opJAt n x' hx')) ∧
          (Even n → ∀ ψ : NeutralConfig n → Config n → ℂ, IsNeutralEigenbasis (hamiltonian (fastW lam) γ ω) ψ →
            (2 : ℝ)⁻¹ ^ (2 * wordLen (j ^ 2) + 2) ≤ avgAbsCov ψ (opJAt n (a + 9) hx) (opJAt n x' hx'))) := by
  obtain ⟨j₀, h12, hres⟩ := fast_resonant h0 h1 hγ hγ8 hq hq'
  refine ⟨j₀, h12, fun j hj r hr hr' n a hF hx x' hx' he => ?_⟩
  have hj12 : 12 ≤ j := h12.trans hj
  have hkr : wordLen (j ^ 2) ≤ r := (three_wordLen_sq_le_two_pow hj12).2.le.trans hr
  obtain ⟨w0, w1⟩ := fast_window_bounds hγ (show γ ≤ 1 by linarith) hq.le (show q ≤ 1 by linarith) (m := j ^ 2) (by nlinarith) (wordLen (j ^ 2))
  refine ⟨(prob_twoWordEvent hγ.le hγ8 hkr hF w0 w1).1, fun ω hω => ⟨hres j hj r hr hr' n a hF ω hω, fun hs => ?_⟩⟩
  rw [fastW_eq] at hs ⊢
  exact WordFamily.avg_resonant (F := fastFamily lam) hj12 (by change j ≤ j ^ 2; nlinarith) (Finset.mem_Ico.2 ⟨hr, hr'⟩) hF
    ((fastFamily lam).hamiltonian_isRealSymm γ ω).isHermitian hs (hres j hj r hr hr' n a hF ω hω) hx hx' he

/-- Lines 1759-1767, 1819-1821: (5.7) for the correlations, `C > 4`; full space and neutral sector, every choice of eigenbases, with measurability; the
threshold depends on `C`, `λ`, `γ` only. -/
theorem fastW_correlationBound {C lam γ : ℝ} (hC : 4 < C) (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ r₀ : ℕ, 4096 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → ∀ n y : ℕ, 9 ≤ y → y + r + (4 * Nat.log 2 r ^ 2 + 10) ≤ n + 9 →
      ∀ (h : y + 2 ≤ n) (h' : y + r + 2 ≤ n),
        CorrelationBound (fastW lam) γ h h' (Real.exp (-Real.exp (C * Real.log (Real.log r) ^ 2))) := by
  have hγ1 : γ ≤ 1 := by linarith
  have hq : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 := by positivity
  have hq' : (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 ≤ 1 / 512 :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ.le hγ1)).trans (by norm_num)
  set q := (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 with hqd
  obtain ⟨j₀, h12, hres⟩ := fast_resonant h0 h1 hγ hγ8 hq hq'
  obtain ⟨s₀, hs⟩ := fast_double_log hC q γ
  obtain ⟨N, hN⟩ := exists_nat_ge s₀
  refine ⟨max 4096 (max N (2 ^ j₀)), le_max_left _ _, fun r hr n y hy hfit h h' => ?_⟩
  have hr0 : 4096 ≤ r := (le_max_left _ _).trans hr
  have hrN : s₀ ≤ r := hN.trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hr)
  have hrj : 2 ^ j₀ ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  set j := Nat.log 2 r with hjd
  have hj : j₀ ≤ j := Nat.le_log_of_pow_le one_lt_two hrj
  have hj12 : 12 ≤ j := h12.trans hj
  have g1 : 2 ^ j ≤ r := Nat.pow_log_le_self 2 (by omega)
  have g2 : r < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two r
  obtain ⟨a, rfl⟩ : ∃ a, y = a + 9 := ⟨y - 9, by omega⟩
  have hF : a + (wordLen (j ^ 2) + r) ≤ n := by unfold wordLen; omega
  obtain ⟨w0, w1⟩ := fast_window_bounds hγ hγ1 hq.le (show q ≤ 1 by linarith) (m := j ^ 2) (by nlinarith) (wordLen (j ^ 2))
  have hW : ∀ ℓ, ((fastFamily lam).toW ℓ).IsHermitian := fun ℓ => ((fastFamily lam).toW_symmetry ℓ).1.isHermitian
  have key := (fastFamily lam).expected_avg_ge hγ.le hγ8 (j := j) hj12 (by change j ≤ j ^ 2; nlinarith) (Finset.mem_Ico.2 ⟨g1, g2⟩) hF w0 w1
    (fun ω => ((fastFamily lam).hamiltonian_isRealSymm γ ω).isHermitian) (ae_hasSimpleSpectrum_aux (fastFamily lam).toW γ n)
    (hres j hj r g1 g2 n a hF) h (x' := a + 9 + r) h' (by omega)
  have hae := aemeasurable_cov_hamiltonian hW γ (opJAt n (a + 9) h) (opJAt n (a + 9 + r) h')
  have hlog : (j : ℝ) ≤ Real.logb 2 r + 1 := by
    have := Real.natLog_le_logb r 2
    push_cast at this; linarith
  have hnum := (Real.exp_le_exp.2 (neg_le_neg (hs r hrN j (by omega) hlog))).trans
    (fast_lower_bounds hq (show q ≤ 1 by linarith) hγ hγ1 (m := j ^ 2) (k := wordLen (j ^ 2)) (by nlinarith) (by unfold wordLen; omega)).1
  rw [fastW_eq]
  exact ⟨fun ψ hψ => ⟨(hae.1 ψ hψ).2, (ENNReal.ofReal_le_ofReal hnum).trans (key.1 ψ hψ)⟩,
    fun hn ψ hψ => ⟨(hae.2 ψ hψ).2, (ENNReal.ofReal_le_ofReal hnum).trans (key.2 hn ψ hψ)⟩⟩

/-- Lines 1764-1766: `C' e^{-c' r^α} < exp(-exp(K (log log r)²))` for all large `r`; from `exp(K (log log r)²) = o(r^α)`. -/
theorem stretched_lt_double_exp (K : ℝ) {C' c' α : ℝ} (hC : 0 < C') (hc : 0 < c') (hα : 0 < α) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → C' * Real.exp (-(c' * (r : ℝ) ^ α)) < Real.exp (-Real.exp (K * Real.log (Real.log r) ^ 2)) := by
  have h1 := ((tendsto_exp_loglog_sq_div_rpow_aux K hα).comp tendsto_natCast_atTop_atTop).eventually_lt_const (show (0 : ℝ) < c' / 2 by positivity)
  have h2 := (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop (show (0 : ℝ) < c' / 2 by positivity)).eventually_gt_atTop
    (Real.log C')
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.1 ((h1.and h2).and (Filter.eventually_gt_atTop 0))
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := hr₀ r hr
  have hp : (0 : ℝ) < (r : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast h5) α
  simp only [Function.comp] at h3 h4
  rw [div_lt_iff₀ hp] at h3
  conv_lhs => rw [← Real.exp_log hC]
  rw [← Real.exp_add, Real.exp_lt_exp]
  linarith

end SpinCorrelations

end
