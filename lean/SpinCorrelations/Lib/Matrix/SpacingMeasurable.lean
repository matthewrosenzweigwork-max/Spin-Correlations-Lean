module

public import SpinCorrelations.Lib.Matrix.WordRotation
public import SpinCorrelations.Lib.Matrix.Doublet
public import SpinCorrelations.Lib.Chain.MeasurableGap
public import SpinCorrelations.Definitions

/-! `M(v,t)` is measurable in `(v,t)`; with `measurable_sMin` and `measurable_gap` this makes the events in (2.26) measurable. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix

theorem measurable_matM {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {v : Ω → Fin m → ℝ} {t : Ω → ℝ} (hv : Measurable v) (ht : Measurable t) :
    Measurable fun ω => matM (v ω) (t ω) := by
  have hs : ∀ s : SignVec m, Measurable fun ω => signDot s (v ω) := fun s =>
    Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hv).const_mul _
  refine Measurable.of_eval_matrix _ fun i j => ?_
  unfold matM
  refine Measurable.add ?_ ((Complex.measurable_ofReal.comp ht).mul measurable_const)
  split_ifs
  · exact Complex.measurable_ofReal.comp (hs _)
  · exact measurable_const

end SpinCorrelations

end
