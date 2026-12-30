module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.IIndepFun_disorder

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The `h_x` and `ξ_I` are mutually independent (lines 140-141). -/
theorem iIndepFun_disorder (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin n ⊕ Interval n) (ω : Disorder n) => (ω i : ℝ))
      (disorderMeasure n) :=
  by exact SpinCorrelations.Provider.iIndepFun_disorder n

end SpinCorrelations

end
