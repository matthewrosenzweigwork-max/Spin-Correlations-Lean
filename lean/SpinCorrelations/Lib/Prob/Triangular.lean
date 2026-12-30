module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Measure

/-! # The difference of two uniform variables: density `(1 - |u|)₊` -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Set
open scoped ENNReal

/-- The triangular law: density `(1 - |u|)₊` (line 683). The name is not in the paper. -/
noncomputable def triangular : Measure ℝ :=
  volume.withDensity fun u => ENNReal.ofReal (1 - |u|)

/-- `|[0,1] ∩ ([0,1] - u)| = (1 - |u|)₊`. -/
theorem volume_Icc_inter_shift (u : ℝ) :
    volume {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ u + y ∈ Icc (0 : ℝ) 1} = ENNReal.ofReal (1 - |u|) := by
  have : {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ u + y ∈ Icc (0 : ℝ) 1} = Icc (max 0 (-u)) (min 1 (1 - u)) := by
    ext y; simp only [mem_ofPred_eq, mem_Icc, sup_le_iff, le_inf_iff]
    constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> (refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  rw [this, Real.volume_Icc]
  congr 1
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith), min_eq_right (by linarith), sub_zero]
  · rw [abs_of_nonpos h, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- Two independent uniform variables on `[0,1]` have a difference with the triangular law (line 683). -/
theorem map_sub_uniform :
    (((volume : Measure ℝ).restrict (Icc 0 1)).prod ((volume : Measure ℝ).restrict (Icc 0 1))).map
      (fun p : ℝ × ℝ => p.1 - p.2) = triangular := by
  ext s hs
  have hm : Measurable fun p : ℝ × ℝ => p.1 - p.2 := by fun_prop
  have hI : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), triangular, withDensity_apply _ hs]
  have h1 : ∀ y : ℝ, (volume.restrict (Icc (0 : ℝ) 1)) ((fun x => (x, y)) ⁻¹'
      ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' s)) =
      ∫⁻ u in s, (Icc (0 : ℝ) 1).indicator 1 (u + y) := by
    intro y
    have hs' : MeasurableSet ((fun x : ℝ => x - y) ⁻¹' s) := (by fun_prop : Measurable _) hs
    rw [show ((fun x => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' s)) = (fun x : ℝ => x - y) ⁻¹' s
      from rfl, Measure.restrict_apply hs', ← measure_preimage_add_right volume y]
    have e : (fun h : ℝ => h + y) ⁻¹' ((fun x : ℝ => x - y) ⁻¹' s ∩ Icc 0 1) =
        s ∩ (fun u => u + y) ⁻¹' Icc 0 1 := by
      ext u; simp
    rw [e, ← lintegral_indicator_one (hs.inter ((by fun_prop : Measurable _) hI)),
      ← lintegral_indicator hs]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ s <;> simp [indicator, hu, neg_le_iff_add_nonneg, le_sub_iff_add_le]
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun u => ?_
    rw [← volume_Icc_inter_shift, ← lintegral_indicator hI]
    have hms : MeasurableSet {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ u + y ∈ Icc (0 : ℝ) 1} :=
      hI.inter ((by fun_prop : Measurable fun y : ℝ => u + y) hI)
    rw [← lintegral_indicator_one hms]
    refine lintegral_congr fun y => ?_
    by_cases h1 : y ∈ Icc (0 : ℝ) 1 <;> by_cases h2 : u + y ∈ Icc (0 : ℝ) 1 <;>
      simp only [indicator, h1, h2, mem_ofPred_eq, ite_true, ite_false, and_self, and_false, false_and, Pi.one_apply]
  · have : Measurable fun p : ℝ × ℝ => (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (p.2 + p.1) :=
      (measurable_one.indicator hI).comp (by fun_prop)
    exact this.aemeasurable

instance : IsProbabilityMeasure triangular := by
  rw [← map_sub_uniform]
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) := ⟨by simp⟩
  infer_instance

/-- The density of a triangular variable shifted by `c` (lines 682-683). -/
theorem map_add_triangular (c : ℝ) :
    triangular.map (fun u => u + c) = volume.withDensity fun u => ENNReal.ofReal (1 - |u - c|) := by
  have hc : Measurable fun u : ℝ => u + c := by fun_prop
  ext s hs
  rw [Measure.map_apply hc hs, triangular, withDensity_apply _ (hc hs), withDensity_apply _ hs,
    ← (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage hs (by fun_prop)]
  simp

/-- A product of real densities (Tonelli). -/
theorem pi_withDensity_ofReal {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} (hf : ∀ i, Integrable (f i))
    (h0 : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i => (volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (f i x)) =
      (volume : Measure (ι → ℝ)).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : ∀ i, Integrable ((s i).indicator (f i)) := fun i => (hf i).indicator (hs i)
  have h2 : ∀ x : ι → ℝ, (univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, f i (x i))) x =
      ENNReal.ofReal (∏ i, (s i).indicator (f i) (x i)) := by
    intro x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [mem_univ_pi] using hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  simp_rw [h2]
  have h3 : ∀ i x, 0 ≤ (s i).indicator (f i) x := fun i x => indicator_nonneg (fun x _ => h0 i x) x
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod h1)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => h3 i _),
    integral_fintype_prod_eq_prod (f := fun i => (s i).indicator (f i)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h3 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (h1 i) (ae_of_all _ (h3 i)), withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s i <;> simp [hx]

end SpinCorrelations

end
