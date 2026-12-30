module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.iIndepFun_disorder`. -/
theorem Provider.iIndepFun_disorder (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin n ⊕ Interval n) (ω : Disorder n) => (ω i : ℝ))
      (disorderMeasure n) :=
  ProbabilityTheory.iIndepFun_pi (X := fun _ (u : unitInterval) => (u : ℝ))
    fun _ => measurable_subtypeVal.aemeasurable

end SpinCorrelations

end
