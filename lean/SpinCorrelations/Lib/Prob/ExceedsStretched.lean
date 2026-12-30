module

public import SpinCorrelations.Lib.Matrix.CorrelationBound
public import SpinCorrelations.Lib.Prob.Asymptotics
public import SpinCorrelations.Lib.Chain.CurrentJ
public import SpinCorrelations.Lib.Chain.Placement
public import SpinCorrelations.Lib.Chain.WellFormed
public import SpinCorrelations.Definitions

/-! # The averages exceed every stretched exponential (lines 270-277, 74-77, 1746-1750) -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Lines 74-77, 270-277, for every family with the words `m ≥ 8` whose bridge weights are `λ` beyond some length `R` (`R = 0` for
`W(λ)`): the average over any eigenbasis, and for `n` even over any neutral eigenbasis, exceeds every stretched exponential at all large
distances. The threshold depends on `R`, `λ`, `γ`, `C'`, `c'`, `α` only. -/
theorem allWords_exceeds (b : ℕ → ℝ) (hW : ∀ ℓ, ((allWords b).toW ℓ).IsHermitian) {R : ℕ} {lam γ : ℝ} (hb : ∀ ℓ, R < ℓ → b ℓ = lam)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {C' c' α : ℝ} (hC : 0 < C') (hc : 0 < c') (hα : 0 < α) :
    ∃ r₀ : ℕ, 256 ≤ r₀ ∧ ∀ (r : ℕ), r₀ ≤ r → ∀ (n y : ℕ), 9 ≤ y → y + r + (4 * Nat.log 2 r + 10) ≤ n + 9 →
      ∀ (h : y + 2 ≤ n) (h' : y + r + 2 ≤ n),
      (∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y h) (opJAt n (y + r) h')) ∂disorderMeasure n) ∧
      (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
        (∀ ω, IsNeutralEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y h) (opJAt n (y + r) h')) ∂disorderMeasure n) := by
  obtain ⟨r₁, hr₁⟩ := stretched_lt_exp_log_sq (27 * (1 + |Real.log γ|)) hC hc hα
  obtain ⟨r₂, hr₂⟩ := exists_nat_ge ((Real.logb 2 (1 / lam) + 14) / 3)
  refine ⟨max (max r₁ r₂) (max 256 R), (le_max_left _ _).trans (le_max_right _ _), fun r hr n y hy hfit h h' => ?_⟩
  have g1 : r₁ ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have g2 : r₂ ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have g3 : 256 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have g4 : R ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam := (lam_window_iff_aux h0 r).1 (hr₂.trans (by exact_mod_cast g2))
  obtain ⟨k1, k2⟩ := correlationBound_twentyseven b hW hγ hγ8 g3 hlam h1 (hb _ (by unfold wordLen; omega)) hy hfit h h'
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (hr₁ r g1)
  exact ⟨fun ψ hψ => hlt.trans_le (k1 ψ hψ).2, fun hn ψ hψ => hlt.trans_le (k2 hn ψ hψ).2⟩

/-- `J_x` and `J_{x+r}` lie on opposite sides of the interval of the `r - 2` sites between them (lines 275-277). -/
theorem opJAt_oppositeSides {n y r : ℕ} (hr : 3 ≤ r) (h : y + 2 ≤ n) (h' : y + r + 2 ≤ n) :
    ∃ (K : Interval n) (S T : Finset (Fin n)), K.len = r - 2 ∧ OppositeSides K S T ∧ SupportedIn S (opJAt n y h) ∧
      SupportedIn T (opJAt n (y + r) h') := by
  refine ⟨Interval.ofStartLen (y + 2) (r - 2) (by omega) (by omega), block n y 2, block n (y + r) 2, ?_, Or.inl ⟨?_, ?_⟩,
    supportedIn_placeAt h opJ, supportedIn_placeAt h' opJ⟩
  · simp only [Interval.len, Interval.ofStartLen]; omega
  · intro x hx; rw [mem_block] at hx
    simp only [Interval.ofStartLen, Fin.lt_def]; omega
  · intro x hx; rw [mem_block] at hx
    simp only [Interval.ofStartLen, Fin.lt_def]; omega

/-- The average is at most the maximum. -/
theorem avgAbsCov_le_maxAbsCov {ι K : Type*} [Fintype ι] [Fintype K] (ψ : K → ι → ℂ) (A B : Matrix ι ι ℂ) :
    avgAbsCov ψ A B ≤ maxAbsCov ψ A B := by
  unfold avgAbsCov maxAbsCov
  rcases isEmpty_or_nonempty K with hK | hK
  · simp
  · rw [inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos), ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => le_ciSup (f := fun k => ‖cov (ψ k) A B‖) (Set.finite_range _).bddAbove k

/-- Lines 273-277: (1.12) of DHH, applied to `A = J_x`, `B = J_{x+r}` with `x = 10`, `n = r + k`, and the `r - 2` sites between them,
contradicts the lower bound for the average, for all real `C` and all `c', α > 0`; the maximum is at least the average. -/
theorem not_stretched_clustering_aux {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (ψ : ∀ n : ℕ, Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ n ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ n ω)) {C c' α : ℝ} (hc : 0 < c') (hα : 0 < α) :
    (¬ ∀ (n : ℕ) (K : Interval n) (S T : Finset (Fin n)) (A B : Op n), OppositeSides K S T →
      SupportedIn S A → SupportedIn T B →
        ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ n ω) A B) ∂disorderMeasure n ≤
          ENNReal.ofReal (C * ‖A‖ * ‖B‖ * γ ^ (c' * (K.len : ℝ) ^ α))) ∧
    ¬ ∀ (n : ℕ) (K : Interval n) (S T : Finset (Fin n)) (A B : Op n), OppositeSides K S T →
      SupportedIn S A → SupportedIn T B →
        ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ n ω) A B) ∂disorderMeasure n ≤
          ENNReal.ofReal (C * ‖A‖ * ‖B‖ * γ ^ (c' * (K.len : ℝ) ^ α)) := by
  have hL : 0 < -Real.log γ := neg_pos.2 (Real.log_neg hγ (by linarith))
  have hcc : 0 < c' * -Real.log γ * (1 / 2 : ℝ) ^ α := by positivity
  obtain ⟨r₀, hr₀, key⟩ := allWords_exceeds (fun _ => lam) (R := 0) (fun ℓ => ((mainFamily lam).toW_symmetry ℓ).1.isHermitian) (fun _ _ => rfl)
    h0 h1 hγ hγ8 (show 0 < |C| + 1 by positivity) hcc hα
  set n := r₀ + (4 * Nat.log 2 r₀ + 10) with hn
  have hy1 : 9 + 2 ≤ n := by omega
  have hl8 : 8 ≤ Nat.log 2 r₀ := Nat.le_log_of_pow_le one_lt_two (by norm_num; exact hr₀)
  have hy2 : 9 + r₀ + 2 ≤ n := by omega
  have hlow := (key r₀ le_rfl n 9 le_rfl (by rw [hn]; omega) hy1 hy2).1 (ψ n) (fun ω => by have := hψ n ω; rwa [mainW_eq] at this)
  have hr3 : 3 ≤ r₀ := by omega
  obtain ⟨K, S, T, hK, hO, hS, hT⟩ := opJAt_oppositeSides hr3 hy1 hy2
  have hup : ENNReal.ofReal (C * ‖opJAt n 9 hy1‖ * ‖opJAt n (9 + r₀) hy2‖ * γ ^ (c' * (K.len : ℝ) ^ α)) ≤
      ENNReal.ofReal ((|C| + 1) * Real.exp (-(c' * -Real.log γ * (1 / 2 : ℝ) ^ α * (r₀ : ℝ) ^ α))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ‖opJAt n 9 hy1‖ = 1 := (norm_placeAt hy1 opJ).trans norm_opJ
    have e2 : ‖opJAt n (9 + r₀) hy2‖ = 1 := (norm_placeAt hy2 opJ).trans norm_opJ
    rw [e1, e2, mul_one, mul_one, hK, Real.rpow_def_of_pos hγ]
    have hr : (r₀ : ℝ) / 2 ≤ ((r₀ - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 2 ≤ r₀ by omega)]
      have : (256 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
      push_cast; linarith
    have h2 : (1 / 2 : ℝ) ^ α * (r₀ : ℝ) ^ α ≤ ((r₀ - 2 : ℕ) : ℝ) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hα.le
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hc hL).le
    refine (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith : |C| ≤ |C| + 1)) (Real.exp_pos _).le).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    linarith
  refine ⟨fun H => ?_, fun H => ?_⟩
  · exact absurd ((H n K S T _ _ hO hS hT).trans hup) (not_le.2 hlow)
  · refine absurd (((lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (avgAbsCov_le_maxAbsCov (ψ n ω) _ _)).trans
      (H n K S T _ _ hO hS hT)).trans hup) (not_le.2 hlow)

end SpinCorrelations

end
