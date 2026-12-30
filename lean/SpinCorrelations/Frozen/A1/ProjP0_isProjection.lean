module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.ProjP0_isProjection

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `P_0` is an orthogonal projection (line 512). -/
theorem projP0_isProjection {m : ℕ} (hm : 2 ≤ m) :
    (projP0 m).IsHermitian ∧ projP0 m * projP0 m = projP0 m :=
  by exact SpinCorrelations.Provider.projP0_isProjection hm

end SpinCorrelations

end
