module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.PlaneCase

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.formProduct_two`. -/
theorem Provider.formProduct_two (v : Fin 2 → ℝ) : formProduct v = |v 0 ^ 2 - v 1 ^ 2| := by
  exact (formProduct_two_aux v).2

end SpinCorrelations

end

