module

public import SpinCorrelations.Definitions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The uniform law on a cube is admissible -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- The hypotheses of Proposition 2.2 hold for `v` uniform on the cube `‖v‖ ≤ 1/2` and `t = 1`. -/
theorem exists_isAdmissibleLaw_aux (m : ℕ) :
    ∃ (μv : Measure (Fin m → ℝ)) (μt : Measure ℝ), IsProbabilityMeasure μv ∧ IsProbabilityMeasure μt ∧
      IsAdmissibleLaw μv μt ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᵐ t ∂μt, t₀ ≤ t := by
  set S := Metric.closedBall (0 : Fin m → ℝ) (1 / 2) with hS
  have hSm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  refine ⟨volume.restrict S, Measure.dirac 1, ⟨?_⟩, inferInstance, ⟨⟨1 / 2, ?_⟩,
    ⟨S.indicator 1, (measurable_const (a := (1 : ENNReal))).indicator hSm, (withDensity_indicator_one hSm).symm, ⟨1, ?_⟩,
      1 / 2, 1, by norm_num, one_pos, ?_⟩, ?_, ⟨1, ?_⟩⟩, 1, one_pos, ?_⟩
  · rw [Measure.restrict_apply_univ, hS, Real.volume_pi_closedBall _ (by norm_num)]; norm_num
  · filter_upwards [ae_restrict_mem hSm] with v hv
    exact mem_closedBall_zero_iff.1 hv
  · refine Filter.Eventually.of_forall fun v => ?_
    rw [ENNReal.ofReal_one]
    exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one' ENNReal
  · refine Filter.Eventually.of_forall fun v hv => ?_
    rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hv.le)]; simp
  · rw [ae_dirac_eq]; exact (one_pos : (0 : ℝ) < 1)
  · rw [ae_dirac_eq]; exact le_refl (1 : ℝ)
  · rw [ae_dirac_eq]; exact le_refl (1 : ℝ)

end SpinCorrelations

end
