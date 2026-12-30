module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.PQBasis

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.projP0_isProjection`. -/
theorem Provider.projP0_isProjection {m : ℕ} (hm : 2 ≤ m) :
    (projP0 m).IsHermitian ∧ projP0 m * projP0 m = projP0 m := by
  exact projP0_isProjection_aux (by omega)

end SpinCorrelations

end
