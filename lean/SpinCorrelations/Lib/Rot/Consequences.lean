module

public import SpinCorrelations.Lib.Rot.MainInput
public import SpinCorrelations.Definitions

/-! Consequences of the lower bound for `C_n` (lines 389-394, 1638-1649), for an `ObstructionInput` with the error `(log n)^{2/α}`. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator ENNReal Topology

variable {W : Interaction} {γ c α : ℝ} {n₀ : ℕ} {E : ∀ n, Set (Disorder n)}

theorem measurable_uncovered_of {Ω : Type*} {n : ℕ} {_ : MeasurableSpace Ω} {R : Ω → Finset (Fin n)}
    (h : ∀ x, MeasurableSet {ω | x ∈ R ω}) (Q : Finset (Fin n)) : Measurable fun ω => (uncovered (R ω) Q : ℝ) := by
  simp only [uncovered_eq_sum]
  exact Finset.measurable_fun_sum _ fun x _ => Measurable.ite (h x) measurable_const measurable_const

/-- An `A` with `c|log γ| A^α = b + 3` (line 1596). -/
theorem exists_admissible {L α b : ℝ} (hL : 0 < L) (hα : 0 < α) (hb : 0 ≤ b) : ∃ a : ℝ, 0 < a ∧ b + 3 ≤ L * a ^ α := by
  refine ⟨((b + 3) / L) ^ (1 / α), by positivity, le_of_eq ?_⟩
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one, mul_div_cancel₀ _ hL.ne']



/-- (4.31), lines 1587-1596, with the printed `h = ⌈A (log n)^{2/α}⌉`: `P(X_n | E_n) ≤ e^{-(log n)²}` if `c|log γ|A^α ≥ b + 3`
and `log n ≥ 1`. -/
theorem ObstructionInput.cond_intrusion_le_exp {b : ℝ}
    (hI : ObstructionInput W γ (fun n => b * Real.log n ^ 2) obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (hα0 : 0 < α) (hα1 : α < 1) {a : ℝ} (ha : 0 < a)
    (hab : b + 3 ≤ c * |Real.log γ| * a ^ α) {n : ℕ} (hn : n₀ ≤ n) (hlog : 1 ≤ Real.log n)
    {B : Interval n → Set (Disorder n)} (hB : CoverCondition γ α c B) :
    ((disorderMeasure n)[|E n]).real (intrusion B (middleSites n 0) (middleSites n (deletedSites α a n))) ≤
      Real.exp (-Real.log n ^ 2) := by
  have hn1 : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    norm_num at hlog
  have h1 := cond_intrusion_le hn1 hγ hγ1 hc hα0.le hB (measurableSet_of_coordSigma (hI.measurable n hn)) (hI.prob n hn)
    (obstructionWordLen n) (obstructionDist n) (deletedSites α a n)
  refine (h1.1.trans h1.2).trans (Real.exp_le_exp.2 ?_)
  have h2 := le_deletedSites_rpow (c := c) (L := |Real.log γ|) (by positivity) hα0 hα1 ha hab hlog
  nlinarith

/-- Lines 1610-1636 for the main error term, lines 1621-1636: the bound (1.10) for every `n ≥ 2`. -/
theorem ObstructionInput.exists_constant_log {b : ℝ} (hb : 0 ≤ b)
    (hI : ObstructionInput W γ (fun n => b * Real.log n ^ 2) obstructionWordLen obstructionDist E n₀) (hn₀ : 3 ≤ n₀)
    (hlarge : ∀ n, n₀ ≤ n → 256 ≤ obstructionDist n ∧ 1 ≤ Real.log n) (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα0 : 0 < α)
    (hα1 : α < 1) (hJ : ∀ n x h, ‖opJAt n x h‖ = 1) {P : ℝ≥0∞} (hP : 0 < P) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
      (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
      CoverCondition γ α c B → IsMeasurableDiagonalization W γ U → TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (c * |Real.log γ| / 2 *
          ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - K * Real.log n ^ (2 / α))) ≤
            eLpNorm Cn P (disorderMeasure n) := by
  have hL := mul_pos hc (abs_log_pos hγ hγ1)
  obtain ⟨a, ha, hab⟩ := exists_admissible hL hα0 hb
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine hI.exists_constant hγ hγ1 hc hα0.le hJ (deletedSites α a) (by omega) (fun n hn => ?_)
    (G := fun n => Real.log n ^ (2 / α)) (δ := Real.log 2 ^ (2 / α)) (K₀ := 47 + 2 * a + b) (by positivity) (fun n hn => ?_)
    (fun n hn => error_terms_le hα0 hα1 ha hb (hlarge n hn).2 (hlarge n hn).1) hP
  · have h2 := le_deletedSites_rpow (c := c) (L := |Real.log γ|) hL.le hα0 hα1 ha hab (hlarge n hn).2
    have h3 := (hlarge n hn).2
    show 3 * Real.log n + b * Real.log n ^ 2 ≤ _
    nlinarith
  · exact Real.rpow_le_rpow hl2.le (Real.log_le_log two_pos (by exact_mod_cast hn)) (by positivity)

/-- Lines 389-390: if `ρ < 1`, then for each `κ < p c|log γ|(1 - ρ)/2` one has `E C_n^p ≥ e^{κ n}` for all large `n`, uniformly
in the data, because `(log n)^{2/α} = o(n)`. -/
theorem ObstructionInput.moments_grow {b : ℝ} (hb : 0 ≤ b)
    (hI : ObstructionInput W γ (fun n => b * Real.log n ^ 2) obstructionWordLen obstructionDist E n₀) (hn₀ : 3 ≤ n₀)
    (hlarge : ∀ n, n₀ ≤ n → 256 ≤ obstructionDist n ∧ 1 ≤ Real.log n) (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα0 : 0 < α)
    (hα1 : α < 1) {s κ : ℝ} (hs : 0 < s) (hκ : κ < s * c * |Real.log γ| * (1 - coverSeries γ α c) / 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
      (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
      CoverCondition γ α c B → IsMeasurableDiagonalization W γ U → TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (κ * n)) ≤ ∫⁻ ω, Cn ω ^ s ∂disorderMeasure n := by
  have hL := mul_pos hc (abs_log_pos hγ hγ1)
  obtain ⟨a, ha, hab⟩ := exists_admissible hL hα0 hb
  set g := c * |Real.log γ| / 2 with hg
  have hg0 : 0 < g := by positivity
  set d := s * g * (1 - coverSeries γ α c) - κ with hd
  have hd0 : 0 < d := by
    have : s * g * (1 - coverSeries γ α c) = s * c * |Real.log γ| * (1 - coverSeries γ α c) / 2 := by rw [hg]; ring
    linarith
  set K₁ := s * g * (47 + 2 * a + b) + s * Real.log 2 + (47 + 2 * a + b) with hK₁
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK₁0 : 0 < K₁ := by positivity
  have hlo : ∀ᶠ n : ℕ in atTop, Real.log n ^ (2 / α) ≤ d / K₁ * n := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop (2 / α) one_pos).comp_tendsto tendsto_natCast_atTop_atTop).def
      (div_pos hd0 hK₁0)
    filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
    simp only [Function.comp_apply, Real.rpow_one] at hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _), Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn
    exact hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlo
  refine ⟨max N n₀, fun n hn B U A Cn hB hU hL' => ?_⟩
  have hn' := le_of_max_le_right hn
  obtain ⟨hr, hlog⟩ := hlarge n hn'
  have hX := hI.cond_intrusion_le_exp hγ hγ1 hc.le hα0 hα1 ha hab hn' hlog hB
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hX' : n * ((disorderMeasure n)[|E n]).real (intrusion B (midSites n (obstructionWordLen n) (obstructionDist n) 0)
      (midSites n (obstructionWordLen n) (obstructionDist n) (deletedSites α a n))) ≤ 1 := by
    calc _ ≤ (n : ℝ) * Real.exp (-Real.log n) :=
          mul_le_mul_of_nonneg_left (hX.trans (Real.exp_le_exp.2 (by nlinarith))) hn0.le
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hn0, mul_inv_cancel₀ hn0.ne']
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (hI.le_lintegral hγ hγ1 hc.le hn' hB hU hL' hX' hs)
  have h1 := mean_uncovered_univ_ge hγ hγ1 hc hα0 hB
  obtain ⟨h2, h3⟩ := error_terms_le hα0 hα1 ha hb hlog hr
  have h4 := hN n (le_of_max_le_left hn)
  set G := Real.log n ^ (2 / α)
  have hG1 : 1 ≤ G := Real.one_le_rpow hlog (by positivity)
  have h5 : K₁ * G ≤ d * n := by
    calc K₁ * G ≤ K₁ * (d / K₁ * n) := mul_le_mul_of_nonneg_left h4 hK₁0.le
      _ = _ := by field_simp
  have h6 := mul_le_mul_of_nonneg_left h1 (mul_pos hs hg0).le
  have h7 := mul_le_mul_of_nonneg_left h2 (mul_pos hs hg0).le
  have h8 : s * Real.log 2 ≤ s * Real.log 2 * G := le_mul_of_one_le_right (by positivity) hG1
  rw [← hg]
  simp only [hK₁, hd] at h5
  nlinarith

/-- Lines 393-394: conclusion (ii) of DHH with constant `C`, for `O = J_x` on `S_x`, is (1.9) with the constant `C_n = C`.
The premises `‖J_x‖ = 1` and the support of `J_x` come from `opJ_properties`, `supportedIn_place`. -/
theorem ConjugationLocality.translateLocality {n : ℕ} {C : ℝ} {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n}
    (h : ConjugationLocality γ c C B U) (hJ : ∀ x h, ‖opJAt n x h‖ = 1)
    (hJs : ∀ x (h : x + 2 ≤ n), SupportedIn (Interval.ofStartLen x 2 two_pos h).sites (opJAt n x h)) (hγ : 0 < γ) :
    ∃ A : ℕ → Interval n → Disorder n → Op n, TranslateLocality γ c B U A fun _ => ENNReal.ofReal C := by
  classical
  have h1 : ∀ (x : ℕ) (ω : Disorder n), ∃ O : Interval n → Op n, ∀ hx : x + 2 ≤ n,
      (∀ (S : Interval n) (O : Op n), SupportedIn S.sites O → ∃ O₁ O₂ : Interval n → Op n,
        IsLocalDecomposition γ c C (coveredSites B ω) (U ω) S O O₁ O₂) →
      ∃ O₁ : Interval n → Op n, IsLocalDecomposition γ c C (coveredSites B ω) (U ω)
        (Interval.ofStartLen x 2 two_pos hx) (opJAt n x hx) O₁ O := by
    intro x ω
    by_cases hx : x + 2 ≤ n ∧ ∀ (S : Interval n) (O : Op n), SupportedIn S.sites O → ∃ O₁ O₂ : Interval n → Op n,
        IsLocalDecomposition γ c C (coveredSites B ω) (U ω) S O O₁ O₂
    · obtain ⟨O₁, O₂, h2⟩ := hx.2 _ _ (hJs x hx.1)
      exact ⟨O₂, fun _ _ => ⟨O₁, h2⟩⟩
    · exact ⟨0, fun h3 h4 => absurd ⟨h3, h4⟩ hx⟩
  choose A hA using h1
  refine ⟨fun x I ω => A x ω I, ?_⟩
  filter_upwards [h] with ω hω x hx
  obtain ⟨O₁, h2⟩ := hA x ω hx hω
  refine ⟨h2.supported₂, h2.sum₂, ENNReal.ofReal_le_ofReal ?_⟩
  have h3 := h2.weighted_le
  rw [hJ, mul_one] at h3
  refine (Finset.sum_le_sum fun I _ => ?_).trans h3
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- Lines 1638-1649: if `C_n ≤ C` almost surely, then `P(ℓ_n(Q_n) > s) ≤ P(Y_n > s) = P(Y_n > s | E_n) ≤ P(X_n | E_n) ≤ e^{-(log n)²}`,
`s = 2 log(2C)/(c|log γ|)`, because on `E_n \ X_n` (4.28) gives `Y_n ≤ ℓ_n(D_n) ≤ s`. -/
theorem ObstructionInput.bounded_constant {b : ℝ}
    (hI : ObstructionInput W γ (fun n => b * Real.log n ^ 2) obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) {a : ℝ} (ha : 0 < a)
    (hab : b + 3 ≤ c * |Real.log γ| * a ^ α) {n : ℕ} (hn : n₀ ≤ n) (hlog : 1 ≤ Real.log n)
    {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n} {A : ℕ → Interval n → Disorder n → Op n}
    {Cn : Disorder n → ℝ≥0∞} (hB : CoverCondition γ α c B) (hU : IsMeasurableDiagonalization W γ U)
    (hL : TranslateLocality γ c B U A Cn) {C : ℝ} (hC : ∀ᵐ ω ∂disorderMeasure n, Cn ω ≤ ENNReal.ofReal C) :
    (disorderMeasure n).real {ω | 2 * Real.log (2 * C) / (c * |Real.log γ|) <
      (uncovered (coveredSites B ω) (middleSites n (deletedSites α a n)) : ℝ)} ≤ Real.exp (-Real.log n ^ 2) := by
  have h1 := hI.left n hn
  have h2 := hI.right n hn
  have hE := hI.measurable n hn
  have hP := hI.prob n hn
  have hE' := measurableSet_of_coordSigma hE
  have h0' : 0 < (disorderMeasure n).real (E n) := (Real.exp_pos _).trans_le hP
  have h0 : disorderMeasure n (E n) ≠ 0 := fun h => by simp [measureReal_def, h] at h0'
  have hLg := mul_pos hc (abs_log_pos hγ hγ1)
  set t := 2 * Real.log (2 * C) / (c * |Real.log γ|) with ht
  set D := middleSites n 0
  set Q := middleSites n (deletedSites α a n)
  have hQD : Q ⊆ D := midSites_subset (Nat.zero_le _)
  set Y : Disorder n → ℝ := fun ω => (uncovered (coveredInside B D ω) Q : ℝ)
  have hYm : MeasurableSet[disorderSigma D] {ω | t < Y ω} := by
    have h3 := (indepSet_mem_coveredInside hB hE).1
    have h4 : Measurable[disorderSigma D] Y := @measurable_uncovered_of _ n (disorderSigma D) _ h3 Q
    exact h4 measurableSet_Ioi
  have hforce : ∀ᵐ ω ∂disorderMeasure n, ω ∈ E n → (uncovered (coveredSites B ω) D : ℝ) ≤ t := by
    filter_upwards [hC, hI.covariance n hn (by omega) (by omega), ae_force hγ hγ1 hc.le hU hL (x := 9)
      (x' := obstructionDist n + 9) (D := midSites n (obstructionWordLen n) (obstructionDist n) 0) (by omega) (by omega)
      fun y hy => by rw [mem_midSites] at hy; omega] with ω h3 h4 h5 h6
    have h7 := (h5 (h4 h6)).2.trans h3
    have h8 : 1 / 2 * Real.exp (c * |Real.log γ| / 2 * uncovered (coveredSites B ω) D) ≤ C := by
      by_contra h9
      rw [not_le] at h9
      exact absurd h7 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h9))
    have h10 := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (c * |Real.log γ| / 2 *
      uncovered (coveredSites B ω) D) ≤ 2 * C)
    rw [Real.log_exp] at h10
    rw [ht, le_div_iff₀ hLg]
    linarith
  calc _ ≤ (disorderMeasure n).real {ω | t < Y ω} := by
        refine measureReal_mono fun ω hω => ?_
        have : (uncovered (coveredSites B ω) Q : ℝ) ≤ Y ω := by
          exact Nat.cast_le.2 (uncovered_eq_of_not_intrusion (B := B) D Q ω).2.1
        exact lt_of_lt_of_le hω this
    _ = ((disorderMeasure n)[|E n]).real {ω | t < Y ω} :=
        (cond_real_eq_of_indepSet hE' (disorderSigma_le D _ hYm) h0 ((indepSet_mem_coveredInside hB hE).2 _ hYm)).symm
    _ ≤ ((disorderMeasure n)[|E n]).real (intrusion B D Q) := by
        have := cond_isProbabilityMeasure h0
        have h3 : ∀ᵐ ω ∂(disorderMeasure n)[|E n], (uncovered (coveredSites B ω) D : ℝ) ≤ t := by
          refine (Measure.ae_smul_measure (c := (disorderMeasure n (E n))⁻¹) ((ae_restrict_iff' hE').2 hforce))
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [h3] with ω h4 h5
        by_contra h6
        have h7 := (uncovered_eq_of_not_intrusion (B := B) D Q ω).1 h6
        have h8 : (uncovered (coveredSites B ω) Q : ℝ) ≤ uncovered (coveredSites B ω) D := by
          exact_mod_cast uncovered_mono hQD
        have h9 : t < (uncovered (coveredInside B D ω) Q : ℝ) := h5
        rw [← h7] at h9
        linarith
    _ ≤ _ := hI.cond_intrusion_le_exp hγ hγ1 hc.le hα0 hα1 ha hab hn hlog hB

end SpinCorrelations
