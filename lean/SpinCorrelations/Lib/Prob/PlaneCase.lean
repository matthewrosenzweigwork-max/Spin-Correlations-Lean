module

public import SpinCorrelations.Lib.Matrix.Signs
public import SpinCorrelations.Definitions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # The case `m = 2`: the integral and the volume estimate diverge logarithmically -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Filter Topology
open scoped Pointwise

/-- Line 918. For `m = 2`, `i = 1` the exponent `i - 1 - m 2^{i-m}` is `-1`; the integral over `(0,1)` is
infinite, and `∫_η^1 dr/r = log(1/η)`. -/
theorem exponentIntegral_two_aux :
    ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2) = -1) ∧
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2))) = ⊤ ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        ∫ r in η..1, r ^ ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2)) = Real.log (1 / η) := by
  have h : (1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2) = -1 := by
    have : (1 : ℝ) - 2 = -1 := by norm_num
    rw [this, Real.rpow_neg_one]; norm_num
  rw [h]
  simp_rw [Real.rpow_neg_one]
  refine ⟨trivial, ?_, fun η h0 _ => integral_inv_of_pos h0 one_pos⟩
  by_contra hne
  have hi : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioo 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => inv_nonneg.2 hr.1.le))]
    exact lt_top_iff_ne_top.2 hne
  have h2 : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  rw [intervalIntegrable_inv_iff] at h2
  rcases h2 with h2 | h2
  · exact zero_ne_one h2
  · exact h2 Set.left_mem_uIcc

/-- Line 919. For `m = 2`: `F(v) = |v_1 + v_2| |v_1 - v_2| = |v_1² - v_2²|`. -/
theorem formProduct_two_aux (v : Fin 2 → ℝ) :
    formProduct v = |v 0 + v 1| * |v 0 - v 1| ∧ formProduct v = |v 0 ^ 2 - v 1 ^ 2| := by
  obtain ⟨h1, h2⟩ := signSeq_first_last_aux (m := 2) le_rfl
  have h2' : signSeq 2 2 = signLast 2 := h2
  have e1 : signDot (signSeq 2 1) v = v 0 + v 1 := by
    rw [h1]; simp [signDot, signFirst, spin, Fin.sum_univ_two]
  have e2 : signDot (signSeq 2 2) v = v 0 - v 1 := by
    rw [h2']; simp [signDot, signLast, spin, Fin.sum_univ_two, sub_eq_add_neg]
  have h : formProduct v = |v 0 + v 1| * |v 0 - v 1| := by
    have : Finset.Icc 1 (2 ^ (2 - 1)) = {1, 2} := rfl
    rw [formProduct, this, Finset.prod_pair (by norm_num), e1, e2]
  exact ⟨h, by rw [h, ← abs_mul]; congr 1; ring⟩

/-- The part of `{|ab| < β}` in the square `|a|, |b| ≤ 1`. -/
def hypSquare (β : ℝ) : Set (Fin 2 → ℝ) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 * x 1| < β}

/-- Half the length of the slice at `a`. -/
noncomputable def sliceHalf (β u : ℝ) : ℝ := (Set.Iic (1 : ℝ)).indicator (fun u => min 1 (β / u)) u

theorem measurable_sliceHalf (β : ℝ) : Measurable (sliceHalf β) :=
  Measurable.indicator (by fun_prop) measurableSet_Iic

theorem sliceHalf_nonneg {β : ℝ} (hβ : 0 < β) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ sliceHalf β u :=
  Set.indicator_apply_nonneg fun _ => le_min zero_le_one (by positivity)

/-- `∫_0^1 min(1, β/u) du = β (1 + log(1/β))`. -/
theorem integral_sliceHalf {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∫ u in Set.Ioi (0 : ℝ), sliceHalf β u = β * (1 + Real.log (1 / β)) := by
  unfold sliceHalf
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one]
  have e1 : Set.EqOn (fun u : ℝ => min 1 (β / u)) (fun _ => 1) (Set.uIoc 0 β) := fun u hu => by
    rw [Set.uIoc_of_le hβ.le] at hu
    exact min_eq_left ((one_le_div hu.1).2 hu.2)
  have e2 : Set.EqOn (fun u : ℝ => min 1 (β / u)) (fun u => β * u⁻¹) (Set.uIcc β 1) := fun u hu => by
    rw [Set.uIcc_of_le hβ1] at hu
    exact min_eq_right ((div_le_one (hβ.trans_le hu.1)).2 hu.1)
  have i1 : IntervalIntegrable (fun u : ℝ => min 1 (β / u)) volume 0 β :=
    (intervalIntegrable_congr e1).2 intervalIntegrable_const
  have i2 : IntervalIntegrable (fun u : ℝ => min 1 (β / u)) volume β 1 := by
    refine (intervalIntegrable_congr (e2.mono Set.uIoc_subset_uIcc)).2 (IntervalIntegrable.const_mul ?_ β)
    rw [intervalIntegrable_inv_iff, Set.uIcc_of_le hβ1]
    exact Or.inr fun h => absurd h.1 (not_le.2 hβ)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => e1 hu),
    intervalIntegral.integral_congr e2, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hβ one_pos]
  simp only [sub_zero, smul_eq_mul]; ring

/-- The area of the part of `{|ab| < β}` in the square `|a|, |b| ≤ 1` is `4β(1 + log(1/β))` for `0 < β ≤ 1`. -/
theorem volume_hypSquare {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    volume (hypSquare β) = ENNReal.ofReal (4 * β * (1 + Real.log (1 / β))) := by
  set S : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |p.1 * p.2| < β} with hS
  have hSm : MeasurableSet S := by
    refine (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const).inter
        (measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.mul measurable_snd)) measurable_const))
  have h1 : volume (hypSquare β) = volume S :=
    (volume_preserving_finTwoArrow ℝ).measure_preimage hSm.nullMeasurableSet
  have h2 : ∀ᵐ a : ℝ, volume (Prod.mk a ⁻¹' S) = ENNReal.ofReal (2 * sliceHalf β |a|) := by
    have h0 : ∀ᵐ a : ℝ, a ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with a ha
    have ha' := abs_pos.2 ha
    by_cases h : |a| ≤ 1
    · have e : sliceHalf β |a| = min 1 (β / |a|) := Set.indicator_of_mem (s := Set.Iic (1 : ℝ)) h _
      rw [e]
      set r := min 1 (β / |a|)
      refine le_antisymm ?_ ?_
      · refine (measure_mono (t := Set.Icc (-r) r) fun b hb => ?_).trans ?_
        · refine abs_le.1 (le_min hb.2.1 ?_)
          have := hb.2.2
          simp only [abs_mul] at this
          rw [le_div_iff₀ ha', mul_comm]; exact this.le
        · rw [Real.volume_Icc]; exact le_of_eq (by congr 1; ring)
      · refine le_trans ?_ (measure_mono (s := Set.Ioo (-r) r) fun b hb => ?_)
        · rw [Real.volume_Ioo]; exact le_of_eq (by congr 1; ring)
        · have hb' := lt_min_iff.1 (abs_lt.2 hb)
          refine ⟨h, hb'.1.le, ?_⟩
          simp only [abs_mul]
          have := (lt_div_iff₀ ha').1 hb'.2
          rwa [mul_comm] at this
    · have e : sliceHalf β |a| = 0 := Set.indicator_of_notMem (s := Set.Iic (1 : ℝ)) h _
      have e' : Prod.mk a ⁻¹' S = ∅ := Set.eq_empty_of_forall_notMem fun b hb => h hb.1
      rw [e, e']; simp
  have h3 : Integrable fun a : ℝ => 2 * sliceHalf β |a| := by
    have hs : Function.support (fun a : ℝ => 2 * sliceHalf β |a|) ⊆ Set.Icc (-1) 1 := fun a ha => by
      by_contra h
      refine ha ?_
      have : ¬ |a| ≤ 1 := fun h' => h (abs_le.1 h')
      simp [sliceHalf, this]
    rw [← integrableOn_iff_integrable_of_support_subset hs]
    refine Measure.integrableOn_of_bounded (M := 2) (by simp) ?_ (Eventually.of_forall fun a => ?_)
    · exact (((measurable_sliceHalf β).comp continuous_abs.measurable).const_mul 2).aestronglyMeasurable
    · have h0 := sliceHalf_nonneg hβ (abs_nonneg a)
      have h1 : sliceHalf β |a| ≤ 1 := by
        unfold sliceHalf
        exact Set.indicator_apply_le' (fun _ => min_le_left _ _) fun _ => zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply hSm, lintegral_congr_ae h2,
    ← ofReal_integral_eq_lintegral_ofReal h3
      (Eventually.of_forall fun a => mul_nonneg zero_le_two (sliceHalf_nonneg hβ (abs_nonneg a)))]
  congr 1
  rw [integral_const_mul, integral_comp_abs (f := sliceHalf β), integral_sliceHalf hβ hβ1]
  ring

/-- `{|ab| < β}` has infinite area: the part in the square of side `2L` is `L` times `hypSquare (β/L²)`. -/
theorem volume_hyp_eq_top {β : ℝ} (hβ : 0 < β) : volume {x : Fin 2 → ℝ | |x 0 * x 1| < β} = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hlog : Tendsto (fun L : ℝ => 4 * β * (1 + Real.log (L ^ 2 / β))) atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) (tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp ?_))
    exact (tendsto_pow_atTop two_ne_zero).atTop_div_const hβ
  obtain ⟨L, hL1, hL2, hL3⟩ := ((hlog.eventually_ge_atTop (r : ℝ)).and
    ((eventually_gt_atTop 0).and ((tendsto_pow_atTop (two_ne_zero (α := ℕ))).eventually_ge_atTop β))).exists
  have hsub : L • hypSquare (β / L ^ 2) ⊆ {x : Fin 2 → ℝ | |x 0 * x 1| < β} := by
    rintro _ ⟨x, hx, rfl⟩
    have := hx.2.2
    rw [lt_div_iff₀ (by positivity)] at this
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    rw [show L * x 0 * (L * x 1) = x 0 * x 1 * L ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg L)]
    exact this
  refine le_trans ?_ (measure_mono hsub)
  rw [Measure.addHaar_smul, volume_hypSquare (by positivity) ((div_le_one (by positivity)).2 hL3),
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (hL1.trans (le_of_eq ?_))
  rw [Module.finrank_fin_fun, abs_of_nonneg (by positivity), one_div, inv_div]
  field_simp

/-- The map `v ↦ (v_1 + v_2, v_1 - v_2)`. -/
noncomputable def sumDiffMap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.mulVecLin !![1, 1; 1, -1]

theorem sumDiffMap_apply (v : Fin 2 → ℝ) : sumDiffMap v 0 = v 0 + v 1 ∧ sumDiffMap v 1 = v 0 - v 1 := by
  simp [sumDiffMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem volume_preimage_sumDiffMap (s : Set (Fin 2 → ℝ)) :
    volume (sumDiffMap ⁻¹' s) = ENNReal.ofReal (1 / 2) * volume s := by
  have h : LinearMap.det sumDiffMap = -2 := by
    rw [sumDiffMap, Matrix.det_mulVecLin, Matrix.det_fin_two_of]; norm_num
  rw [Measure.addHaar_preimage_linearMap volume (by rw [h]; norm_num), h]
  congr 2; norm_num [abs_of_neg]

/-- Lines 918-919. In the coordinates `a = v_1 + v_2`, `b = v_1 - v_2`: `{|v_1² - v_2²| < β}` has infinite area for
every `β > 0`; the part with `|a|, |b| ≤ 1` lies in the square `[-1,1]²` and has area `2β(1 + log(1/β))` for `0 < β ≤ 1`. -/
theorem volume_plane_two : (∀ β : ℝ, 0 < β → volume {v : Fin 2 → ℝ | |v 0 ^ 2 - v 1 ^ 2| < β} = ⊤) ∧
    ∀ β : ℝ, 0 < β → β ≤ 1 →
      (∀ v : Fin 2 → ℝ, |v 0 + v 1| ≤ 1 → |v 0 - v 1| ≤ 1 → ‖v‖ ≤ 1) ∧
      volume {v : Fin 2 → ℝ | |v 0 + v 1| ≤ 1 ∧ |v 0 - v 1| ≤ 1 ∧ |v 0 ^ 2 - v 1 ^ 2| < β} =
        ENNReal.ofReal (2 * β * (1 + Real.log (1 / β))) := by
  have e : ∀ v : Fin 2 → ℝ, v 0 ^ 2 - v 1 ^ 2 = (v 0 + v 1) * (v 0 - v 1) := fun v => by ring
  refine ⟨fun β hβ => ?_, fun β hβ hβ1 => ⟨fun v h1 h2 => ?_, ?_⟩⟩
  · have h := volume_preimage_sumDiffMap {x : Fin 2 → ℝ | |x 0 * x 1| < β}
    rw [volume_hyp_eq_top hβ, ENNReal.mul_top (by simp)] at h
    rw [← h]; congr 1; ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, (sumDiffMap_apply v).1, (sumDiffMap_apply v).2, e]
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    rw [abs_le] at h1 h2
    intro i
    rw [Real.norm_eq_abs, abs_le]
    fin_cases i <;> simp <;> constructor <;> linarith
  · have h := volume_preimage_sumDiffMap (hypSquare β)
    rw [volume_hypSquare hβ hβ1, ← ENNReal.ofReal_mul (by norm_num)] at h
    have e' : {v : Fin 2 → ℝ | |v 0 + v 1| ≤ 1 ∧ |v 0 - v 1| ≤ 1 ∧ |v 0 ^ 2 - v 1 ^ 2| < β} =
        sumDiffMap ⁻¹' hypSquare β := by
      ext v
      simp only [hypSquare, Set.mem_ofPred_eq, Set.mem_preimage, (sumDiffMap_apply v).1, (sumDiffMap_apply v).2, e]
    rw [e', h]; congr 1; ring

/-- The volume estimate of line 852 fails for `m = 2`. -/
theorem formProduct_two_sublevel_aux :
    (∀ b : ℝ, 0 < b → volume {v : Fin 2 → ℝ | formProduct v < b} = ⊤) ∧
      Tendsto (fun b : ℝ => volume {v : Fin 2 → ℝ | ‖v‖ ≤ 1 ∧ formProduct v < b} / ENNReal.ofReal b)
        (𝓝[>] 0) (𝓝 ⊤) := by
  simp_rw [(formProduct_two_aux _).2]
  refine ⟨volume_plane_two.1, ?_⟩
  have h1 : Tendsto (fun b : ℝ => 2 * (1 + Real.log (1 / b))) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop two_pos (tendsto_atTop_add_const_left _ _ ?_)
    simp_rw [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp h1) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with b hb
  obtain ⟨h2, h3⟩ := volume_plane_two.2 b hb.1 hb.2.le
  rw [Function.comp_apply, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hb.1)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul' hb.1.le]
  refine le_trans (le_of_eq ?_) (measure_mono (s := {v : Fin 2 → ℝ | |v 0 + v 1| ≤ 1 ∧ |v 0 - v 1| ≤ 1 ∧
    |v 0 ^ 2 - v 1 ^ 2| < b}) fun v hv => ⟨h2 v hv.1 hv.2.1, hv.2.2⟩)
  rw [h3]; congr 1; ring

end SpinCorrelations

end
