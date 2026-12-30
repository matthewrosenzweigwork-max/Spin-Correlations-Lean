module

public import SpinCorrelations.Lib.Matrix.Doublet
public import SpinCorrelations.Lib.Prob.SublevelVolume
public import SpinCorrelations.Definitions

/-! # The probability of a small spacing: lower bound, and transfer of the volume estimate -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- Line 810: a law of a positive number gives positive mass to `{t ≥ t₀}` for some `t₀ > 0`. -/
theorem exists_pos_mass {μt : Measure ℝ} [IsProbabilityMeasure μt] (h : ∀ᵐ t ∂μt, 0 < t) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ 0 < μt (Set.Ici t₀) := by
  by_contra hc
  push Not at hc
  have h1 : μt (⋃ j : ℕ, Set.Ici (1 / ((j : ℝ) + 1))) = 0 :=
    measure_iUnion_null fun j => le_antisymm (hc _ (by positivity)) zero_le
  have h2 : ∀ᵐ t ∂μt, t ∉ ⋃ j : ℕ, Set.Ici (1 / ((j : ℝ) + 1)) := measure_eq_zero_iff_ae_notMem.1 h1
  obtain ⟨t, ht, ht'⟩ := (h.and h2).exists
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt ht
  exact ht' (Set.mem_iUnion.2 ⟨j, hj.le⟩)

theorem abs_signDot_le_norm {m : ℕ} (s : SignVec m) (v : Fin m → ℝ) : |signDot s v| ≤ m * ‖v‖ := by
  unfold signDot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(spin (s i) : ℝ) * v i| ≤ ∑ _i : Fin m, ‖v‖ := Finset.sum_le_sum fun i _ => by
        have : |(spin (s i) : ℝ)| = 1 := by cases s i <;> simp [spin]
        rw [abs_mul, this, one_mul]; exact norm_le_pi_norm v i
    _ = m * ‖v‖ := by simp

/-- The constant `mc = min(1, t₀)/2` of the event `‖v‖ < c ε^{1/D}`. -/
noncomputable def ballConst (t₀ : ℝ) : ℝ := min 1 t₀ / 2

/-- Lines 811-813. For `t ≥ t₀`, `‖v‖_∞ < c ε^{1/D}` with `mc = min(1,t₀)/2` and `ε < 2^{-D}`, the numbers
`d_j = s^j·v` satisfy `|d_j| ≤ m‖v‖_∞ ≤ qt`, where `q = mc ε^{1/D}/t` lies in `(0, 1/4)`. -/
theorem abs_signDot_le_of_ball {m : ℕ} (hm : 1 ≤ m) {t₀ t ε : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hε : 0 < ε)
    (hε1 : ε < (1 / 2) ^ 2 ^ (m - 1)) {v : Fin m → ℝ}
    (hv : ‖v‖ < ballConst t₀ / m * ε ^ ((1 : ℝ) / 2 ^ (m - 1))) :
    0 < ballConst t₀ * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t ∧
      ballConst t₀ * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t < 1 / 4 ∧
      ∀ j, |signDot (signSeq m j) v| ≤ ballConst t₀ * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t * t := by
  have ht' : 0 < t := ht₀.trans_le ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < ballConst t₀ := by unfold ballConst; positivity
  have hx : 0 < ε ^ ((1 : ℝ) / 2 ^ (m - 1)) := Real.rpow_pos_of_pos hε _
  have hx1 : ε ^ ((1 : ℝ) / 2 ^ (m - 1)) < 1 / 2 := by
    have h1 := Real.rpow_lt_rpow hε.le hε1 (show (0 : ℝ) < 1 / 2 ^ (m - 1) by positivity)
    rwa [← Real.rpow_natCast (1 / 2 : ℝ), ← Real.rpow_mul (by norm_num), Nat.cast_pow, Nat.cast_two,
      mul_one_div_cancel (by positivity), Real.rpow_one] at h1
  refine ⟨by positivity, ?_, fun j => ?_⟩
  · rw [div_lt_iff₀ ht']
    have h2 : ballConst t₀ ≤ t / 2 := by
      unfold ballConst; have := min_le_right 1 t₀; linarith
    nlinarith
  · rw [div_mul_cancel₀ _ ht'.ne']
    refine (abs_signDot_le_norm _ v).trans ?_
    have := mul_le_mul_of_nonneg_left hv.le hm'.le
    refine this.trans (le_of_eq ?_)
    field_simp

/-- `gap(K) ≤ 2 s_min(M)`: `±s_min(M)` are two members of the multiset of eigenvalues (line 815). -/
theorem gap_opK_le {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) : gap (opK v t) ≤ 2 * sMin (matM v t) := by
  have h := roots_charpoly_opK_central hm v t
  set σ := sMin (matM v t) with hσ
  have h0 : 0 ≤ σ := sMin_nonneg v t
  have hmem : ({(σ : ℂ), ((-σ : ℝ) : ℂ)} : Multiset ℂ) ≤ (opK v t).charpoly.roots := by
    rw [h, Multiset.map_add]
    refine le_trans (le_of_eq ?_) (Multiset.le_add_right _ _)
    simp
  have hnorm : ‖(σ : ℂ) - ((-σ : ℝ) : ℂ)‖ = 2 * σ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, sub_neg_eq_add, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
  rw [← hnorm]
  unfold gap
  refine csInf_le ⟨0, ?_⟩ ⟨_, _, hmem, rfl⟩
  rintro _ ⟨a, b, -, rfl⟩; exact norm_nonneg _

/-- Lines 814-818. On the same event, `gap(K) ≤ 2 s_min(M) ≤ 2t q^D ≤ 2(mc)^D t₀^{1-D} ε < ε`. -/
theorem spacing_lt_of_ball {m : ℕ} (hm : 3 ≤ m) {t₀ t ε : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hε : 0 < ε)
    (hε1 : ε < (1 / 2) ^ 2 ^ (m - 1)) {v : Fin m → ℝ}
    (hv : ‖v‖ < ballConst t₀ / m * ε ^ ((1 : ℝ) / 2 ^ (m - 1))) :
    gap (opK v t) ≤ 2 * sMin (matM v t) ∧
      2 * sMin (matM v t) ≤ 2 * t * (ballConst t₀ * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t) ^ 2 ^ (m - 1) ∧
      2 * t * (ballConst t₀ * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t) ^ 2 ^ (m - 1) < ε := by
  have ht' : 0 < t := ht₀.trans_le ht
  obtain ⟨-, -, hd⟩ := abs_signDot_le_of_ball (by omega) ht₀ ht hε hε1 hv
  refine ⟨gap_opK_le (by omega) v t, ?_, ?_⟩
  · have := sMin_le_mul_pow v ht' fun j _ _ => hd j
    linarith
  · obtain ⟨d, hd'⟩ : ∃ d, 2 ^ (m - 1) = d + 2 :=
      ⟨2 ^ (m - 1) - 2, by have := Nat.pow_le_pow_right two_pos (show 1 ≤ m - 1 by omega); omega⟩
    have hx : (ε ^ ((1 : ℝ) / 2 ^ (m - 1))) ^ 2 ^ (m - 1) = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, Nat.cast_pow, Nat.cast_two,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    rw [div_pow, mul_pow, hx, hd']
    have h1 : 0 < min 1 t₀ := lt_min one_pos ht₀
    have h2 : (min 1 t₀) ^ (d + 2) ≤ t ^ (d + 1) := by
      rw [pow_succ]
      calc (min 1 t₀) ^ (d + 1) * min 1 t₀ ≤ t ^ (d + 1) * 1 :=
            mul_le_mul (pow_le_pow_left₀ h1.le ((min_le_right _ _).trans ht) _) (min_le_left _ _) h1.le (by positivity)
        _ = _ := mul_one _
    have h3 : ballConst t₀ ^ (d + 2) ≤ t ^ (d + 1) / 4 := by
      rw [ballConst, div_pow]
      refine div_le_div₀ (by positivity) h2 (by norm_num) ?_
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : 2 * t * (ballConst t₀ ^ (d + 2) * ε / t ^ (d + 2)) = 2 * (ballConst t₀ ^ (d + 2) / t ^ (d + 1)) * ε := by
      rw [pow_succ t (d + 1)]; field_simp
    have h5 : ballConst t₀ ^ (d + 2) / t ^ (d + 1) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [h4]; nlinarith

/-- Mass of a small cube, for a density at least `κ` near the origin. -/
theorem ball_mass_ge {m : ℕ} {μv : Measure (Fin m → ℝ)} {f : (Fin m → ℝ) → ENNReal} (hμ : μv = volume.withDensity f)
    {δ κ : ℝ} (hκ : 0 ≤ κ) (hf : ∀ᵐ v, ‖v‖ < δ → ENNReal.ofReal κ ≤ f v) {r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ) :
    ENNReal.ofReal (κ * (2 * r) ^ m) ≤ μv {v | ‖v‖ < r} := by
  have e : {v : Fin m → ℝ | ‖v‖ < r} = Metric.ball 0 r := by ext; simp
  rw [e, hμ, withDensity_apply _ Metric.isOpen_ball.measurableSet]
  calc ENNReal.ofReal (κ * (2 * r) ^ m) = ∫⁻ _ in Metric.ball (0 : Fin m → ℝ) r, ENNReal.ofReal κ := by
        rw [setLIntegral_const, Real.volume_pi_ball _ hr, ENNReal.ofReal_mul hκ, Fintype.card_fin]
    _ ≤ _ := setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
        (hf.mono fun v hv hb => hv ((mem_ball_zero_iff.1 hb).trans_le hrδ))

/-- Lines 818-823. For independent `v`, `t` with laws `μv`, `μt`, a density of `v` at least `κ` on `‖v‖ < δ`, and
`c ε^{1/D} ≤ δ`: `ℙ(t ≥ t₀, ‖v‖_∞ < c ε^{1/D}) ≥ ℙ(t ≥ t₀) κ (2c)^m ε^{m/D}`. -/
theorem prob_ball_ge {m : ℕ} {μv : Measure (Fin m → ℝ)} {μt : Measure ℝ} [IsFiniteMeasure μt] {f : (Fin m → ℝ) → ENNReal}
    (hμ : μv = volume.withDensity f) {δ κ : ℝ} (hκ : 0 ≤ κ) (hf : ∀ᵐ v, ‖v‖ < δ → ENNReal.ofReal κ ≤ f v)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {v : Ω → Fin m → ℝ} {t : Ω → ℝ}
    (hvm : AEMeasurable v P) (htm : AEMeasurable t P) (hv : P.map v = μv) (ht : P.map t = μt)
    (hi : ProbabilityTheory.IndepFun v t P) {c ε t₀ : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hδ : c * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) ≤ δ) :
    μt.real (Set.Ici t₀) * (κ * (2 * c) ^ m) * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤
      P.real {ω | t₀ ≤ t ω ∧ ‖v ω‖ < c * ε ^ ((1 : ℝ) / 2 ^ (m - 1))} := by
  set r := c * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) with hr
  have hr0 : 0 < r := mul_pos hc (Real.rpow_pos_of_pos hε _)
  have hb : MeasurableSet {v : Fin m → ℝ | ‖v‖ < r} := measurableSet_lt measurable_norm measurable_const
  have e : {ω | t₀ ≤ t ω ∧ ‖v ω‖ < r} = v ⁻¹' {v | ‖v‖ < r} ∩ t ⁻¹' Set.Ici t₀ := by
    ext; exact and_comm
  rw [e, measureReal_def, measureReal_def, hi.measure_inter_preimage_eq_mul _ _ hb measurableSet_Ici, ← Measure.map_apply_of_aemeasurable hvm hb,
    ← Measure.map_apply_of_aemeasurable htm measurableSet_Ici, hv, ht, ENNReal.toReal_mul, mul_assoc, mul_comm]
  have hfin : μv {v | ‖v‖ < r} ≠ ⊤ := by
    rw [← hv]; exact measure_ne_top _ _
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  have h1 := ball_mass_ge hμ hκ hf hr0 hδ
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
  refine le_trans (le_of_eq ?_) h2
  have hx : (ε ^ ((1 : ℝ) / 2 ^ (m - 1))) ^ m = ε ^ ((m : ℝ) / 2 ^ (m - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; congr 1; ring
  rw [hr, ← mul_assoc, mul_pow (2 * c), hx, mul_assoc]

/-- The two-sided estimate for a function `G(v, t)` (a spacing), from an inclusion of events on both sides: small `v` makes `G`
small, and `G(v,t) < ε` implies `F(v) < Bε` for almost all `v`, `t`. -/
theorem two_sided_of_inclusions {m : ℕ} (hm : 3 ≤ m) {μv : Measure (Fin m → ℝ)} {μt : Measure ℝ}
    (hlaw : IsAdmissibleLaw μv μt) (G : (Fin m → ℝ) → ℝ → ℝ)
    (hlow : ∀ t₀ t ε : ℝ, 0 < t₀ → t₀ ≤ t → 0 < ε → ε < (1 / 2) ^ 2 ^ (m - 1) → ∀ v : Fin m → ℝ,
      ‖v‖ < ballConst t₀ / m * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) → G v t < ε)
    {B : ℝ} (hB : 0 < B) {p : (Fin m → ℝ) → Prop} {q : ℝ → Prop} (hp : ∀ᵐ v ∂μv, p v) (hq : ∀ᵐ t ∂μt, q t)
    (hup : ∀ v t ε, p v → q t → 0 < ε → G v t < ε → formProduct v < B * ε) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v : Ω → Fin m → ℝ) (t : Ω → ℝ), AEMeasurable v P → AEMeasurable t P →
        P.map v = μv → P.map t = μt → ProbabilityTheory.IndepFun v t P →
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤ P.real {ω | G (v ω) (t ω) < ε} ∧
          P.real {ω | G (v ω) (t ω) < ε} ≤ C * ε ^ ((m : ℝ) / 2 ^ (m - 1)) := by
  by_cases hprob : IsProbabilityMeasure μt
  swap
  · refine ⟨1, 1, 1, one_pos, one_pos, one_pos, fun Ω _ P _ v t _ htm _ ht => absurd ?_ hprob⟩
    rw [← ht]; infer_instance
  obtain ⟨f, -, hf, ⟨B', hB'⟩, δ, κ, hδ, hκ, hfκ⟩ := hlaw.density
  obtain ⟨t₀, ht₀, hpos⟩ := exists_pos_mass hlaw.pos
  obtain ⟨V, hV, hvol⟩ := volume_formProduct_lt_le hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set c₀ := ballConst t₀ / m with hc₀
  have hc₀' : 0 < c₀ := div_pos (by unfold ballConst; positivity) hm'
  have hD : (0 : ℝ) < 2 ^ (m - 1) := by positivity
  set A := max B' 1 with hA
  have hA0 : 0 < A := lt_max_of_lt_right one_pos
  have hpos' : 0 < μt.real (Set.Ici t₀) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  refine ⟨μt.real (Set.Ici t₀) * (κ * (2 * c₀) ^ m), A * (V * B ^ ((m : ℝ) / 2 ^ (m - 1))),
    min ((1 / 2) ^ 2 ^ (m - 1)) ((δ / c₀) ^ ((2 : ℝ) ^ (m - 1))), by positivity, by positivity,
    lt_min (by positivity) (by positivity), fun Ω _ P _ v t hvm htm hv ht hi ε hε hεlt => ⟨?_, ?_⟩⟩
  · have h1 := hεlt.trans_le (min_le_left _ _)
    have h2 := hεlt.trans_le (min_le_right _ _)
    refine (prob_ball_ge hf hκ.le hfκ P hvm htm hv ht hi hc₀' hε ?_).trans
      (measureReal_mono fun ω hω => hlow t₀ (t ω) ε ht₀ hω.1 hε h1 (v ω) hω.2)
    have h3 := Real.rpow_le_rpow hε.le h2.le (show (0 : ℝ) ≤ 1 / 2 ^ (m - 1) by positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hD.ne', Real.rpow_one, le_div_iff₀ hc₀'] at h3
    linarith
  · have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | G (v ω) (t ω) < ε} → ω ∈ v ⁻¹' {v | formProduct v < B * ε} := by
      rw [← hv] at hp; rw [← ht] at hq
      filter_upwards [ae_of_ae_map hvm hp, ae_of_ae_map htm hq] with ω h1 h2 h3
      exact hup _ _ _ h1 h2 hε h3
    have hFm : MeasurableSet {v : Fin m → ℝ | formProduct v < B * ε} := by
      refine measurableSet_lt ?_ measurable_const
      unfold formProduct signDot
      exact Finset.measurable_fun_prod _ fun j _ => continuous_abs.measurable.comp (by fun_prop)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc P {ω | G (v ω) (t ω) < ε} ≤ P (v ⁻¹' {v | formProduct v < B * ε}) := measure_mono_ae hsub
      _ = ∫⁻ v in {v : Fin m → ℝ | formProduct v < B * ε}, f v := by
          rw [← Measure.map_apply_of_aemeasurable hvm hFm, hv, hf, withDensity_apply _ hFm]
      _ ≤ ∫⁻ _ in {v : Fin m → ℝ | formProduct v < B * ε}, ENNReal.ofReal A :=
          lintegral_mono_ae (ae_restrict_of_ae (hB'.mono fun v hv =>
            hv.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (V * (B * ε) ^ ((m : ℝ) / 2 ^ (m - 1))) := by
          rw [setLIntegral_const]; exact mul_le_mul_right (hvol _ (by positivity)) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul hA0.le, Real.mul_rpow hB.le hε.le]; congr 1; ring

end SpinCorrelations

end
