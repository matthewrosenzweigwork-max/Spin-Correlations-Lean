module

public import SpinCorrelations.Lib.Rot.MainResonance

/-! The remaining steps of the proof of Proposition 1.2 with the printed constants, and the contradiction with DHH (lines 389-394, 1587-1608). -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator ENNReal Topology

variable {W : Interaction} {γ c α : ℝ} {n₀ : ℕ} {E : ∀ n, Set (Disorder n)}

/-- Lines 1587-1596, (4.31), for events with `P(E_n) ≥ e^{-b(log n)²}` (`mainInput` for `mainW λ`), `h = ⌈A (log n)^{2/α}⌉`:
`P(X_n | E_n) ≤ n² γ^{c h^α} / P(E_n) ≤ exp(2 log n + (b - c|log γ|A^α)(log n)²) ≤ e^{-(log n)²}` if `c|log γ|A^α ≥ b + 3` and `log n ≥ 1`. -/
theorem ObstructionInput.intrusion_chain {b : ℝ}
    (hI : ObstructionInput W γ (fun n => b * Real.log n ^ 2) obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (hα0 : 0 < α) (hα1 : α < 1) {a : ℝ} (ha : 0 < a)
    (hab : b + 3 ≤ c * |Real.log γ| * a ^ α) {n : ℕ} (hn : n₀ ≤ n) (hlog : 1 ≤ Real.log n)
    {B : Interval n → Set (Disorder n)} (hB : CoverCondition γ α c B) :
    ((disorderMeasure n)[|E n]).real (intrusion B (middleSites n 0) (middleSites n (deletedSites α a n))) ≤
        (n : ℝ) ^ 2 * γ ^ (c * (deletedSites α a n : ℝ) ^ α) / (disorderMeasure n).real (E n) ∧
      (n : ℝ) ^ 2 * γ ^ (c * (deletedSites α a n : ℝ) ^ α) / (disorderMeasure n).real (E n) ≤
        Real.exp (2 * Real.log n + (b - c * |Real.log γ| * a ^ α) * Real.log n ^ 2) ∧
      Real.exp (2 * Real.log n + (b - c * |Real.log γ| * a ^ α) * Real.log n ^ 2) ≤ Real.exp (-Real.log n ^ 2) := by
  have hn1 : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    norm_num at hlog
  have h1 := cond_intrusion_le hn1 hγ hγ1 hc hα0.le hB (measurableSet_of_coordSigma (hI.measurable n hn)) (hI.prob n hn)
    (obstructionWordLen n) (obstructionDist n) (deletedSites α a n)
  have h2 := le_deletedSites_rpow (c := c) (L := |Real.log γ|) (b := c * |Real.log γ| * a ^ α - 3) (by positivity) hα0 hα1 ha
    (by linarith) hlog
  refine ⟨h1.1, h1.2.trans (Real.exp_le_exp.2 ?_), Real.exp_le_exp.2 ?_⟩
  · show 2 * Real.log n + b * Real.log n ^ 2 - _ ≤ _
    linarith
  · have h3 := mul_le_mul_of_nonneg_right hab (sq_nonneg (Real.log n))
    nlinarith

/-- Lines 1599-1608, with one admissible `A` (for `mainW λ` the premise `hI` is `mainInput`):
`E[ℓ_n(D_n) | E_n] ≥ E ℓ_n([1,n]) - |[1,n] \ Q_n| - n e^{-(log n)²} ≥ E ℓ_n([1,n]) - (47 + 2A + b)(log n)^{2/α}`. -/
theorem ObstructionInput.mean_ge {b : ℝ} (hb : 0 ≤ b)
    (hI : ObstructionInput W γ (fun n => b * Real.log n ^ 2) obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (hα0 : 0 < α) (hα1 : α < 1) {a : ℝ} (ha : 0 < a)
    (hab : b + 3 ≤ c * |Real.log γ| * a ^ α) {n : ℕ} (hn : n₀ ≤ n) (hlog : 1 ≤ Real.log n) (hr : 256 ≤ obstructionDist n)
    {B : Interval n → Set (Disorder n)} (hB : CoverCondition γ α c B) :
    ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - ((middleSites n (deletedSites α a n))ᶜ.card : ℝ) -
        n * Real.exp (-Real.log n ^ 2) ≤ ∫ ω, (uncovered (coveredSites B ω) (middleSites n 0) : ℝ) ∂(disorderMeasure n)[|E n] ∧
      ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - (47 + 2 * a + b) * Real.log n ^ (2 / α) ≤
        ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - ((middleSites n (deletedSites α a n))ᶜ.card : ℝ) -
          n * Real.exp (-Real.log n ^ 2) := by
  have h0' : 0 < (disorderMeasure n).real (E n) := (Real.exp_pos _).trans_le (hI.prob n hn)
  have h0 : disorderMeasure n (E n) ≠ 0 := fun h => by simp [measureReal_def, h] at h0'
  have h1 := le_cond_integral_uncovered hB (D := middleSites n 0) (Q := middleSites n (deletedSites α a n))
    (midSites_subset (Nat.zero_le _)) (hI.measurable n hn) h0
  have h2 := hI.cond_intrusion_le_exp hγ hγ1 hc hα0 hα1 ha hab hn hlog hB
  have hrn : obstructionDist n ≤ n := by unfold obstructionDist; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 := mul_le_mul_of_nonneg_left h2 hn0.le
  refine ⟨by linarith, ?_⟩
  have h4 : ((middleSites n (deletedSites α a n))ᶜ.card : ℝ) ≤
      ((obstructionWordLen n + (n - obstructionDist n) + 2 * deletedSites α a n : ℕ) : ℝ) :=
    Nat.cast_le.2 (card_compl_midSites_le (n := n) (p := obstructionWordLen n) hrn)
  have h5 := (error_terms_le hα0 hα1 ha hb hlog hr).1
  have h6 : n * Real.exp (-Real.log n ^ 2) ≤ 1 := by
    calc _ ≤ (n : ℝ) * Real.exp (-Real.log n) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hn0.le
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hn0, mul_inv_cancel₀ hn0.ne']
  linarith

theorem mainW_no_uniform_locality_aux {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (hρ : coverSeries γ α c < 1) (C : ℝ) :
    ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → ¬ ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      IsMeasurableDiagonalization (mainW lam) γ U ∧ CoverCondition γ α c B ∧ ConjugationLocality γ c C B U := by
  have hγ1 : γ < 1 := by linarith
  obtain ⟨n₁, hn₁, hlarge, hI⟩ := mainInput h0 h1 hγ hγ8
  have hL := mul_pos hc (abs_log_pos hγ hγ1)
  have hρ' : 0 < 1 - coverSeries γ α c := by linarith
  set κ := c * |Real.log γ| * (1 - coverSeries γ α c) / 4 with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ : κ < 1 * c * |Real.log γ| * (1 - coverSeries γ α c) / 2 := by
    have : 0 < c * |Real.log γ| * (1 - coverSeries γ α c) := by positivity
    rw [hκdef]; linarith
  obtain ⟨N, hN⟩ := hI.moments_grow (rareConst_pos γ).le hn₁ hlarge hγ hγ1 hc hα0 hα1 one_pos hκ
  obtain ⟨M, hM⟩ := exists_nat_gt (C / κ)
  refine ⟨max N (max M 1), fun n hn => ?_⟩
  rintro ⟨B, U, hU, hB, hloc⟩
  obtain ⟨A, hA⟩ := hloc.translateLocality (norm_opJAt n) (fun x h => supportedIn_opJAt h) hγ
  have h2 := hN n (le_of_max_le_left hn) B U A _ hB hU hA
  simp only [ENNReal.rpow_one, lintegral_const, measure_univ, mul_one] at h2
  have h4 : C < κ * n := by
    have h5 : (M : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left (le_of_max_le_right hn)
    rw [div_lt_iff₀ hκ0] at hM
    nlinarith
  have h5 := Real.add_one_le_exp (κ * n)
  exact absurd h2 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (by linarith)))

/-- Lines 390-393: given `c`, `α`, `C`, `γ₀`, take `γ < min(γ₀, 1/8)` with `ρ < 1`; then the first moment of `C_n = C` would be at
least `e^{κn}` for all large `n`. -/
theorem mainW_not_dhh_aux {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ¬ ∃ c α C γ₀ : ℝ, 0 < c ∧ 0 < α ∧ α < 1 ∧ 0 < γ₀ ∧
      ∀ n : ℕ, 1 ≤ n → ∀ γ : ℝ, 0 < γ → γ < γ₀ →
        ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
          IsMeasurableDiagonalization (mainW lam) γ U ∧ CoverCondition γ α c B ∧ ConjugationLocality γ c C B U := by
  rintro ⟨c, α, C, γ₀, hc, hα0, hα1, hγ₀, h⟩
  have h2 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), coverSeries γ α c < 1 := (tendsto_coverSeries_zero hc hα0).eventually_lt_const one_pos
  have h3 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioo 0 (min γ₀ (1 / 8)) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨γ, hρ, hγ, hγ'⟩ := (h2.and h3).exists
  obtain ⟨n₂, hn₂⟩ := mainW_no_uniform_locality_aux h0 h1 hγ (hγ'.le.trans (min_le_right _ _)) hc hα0 hα1 hρ C
  exact hn₂ (max n₂ 1) (le_max_left _ _) (h _ (le_max_right _ _) γ hγ (hγ'.trans_le (min_le_left _ _)))

end SpinCorrelations
