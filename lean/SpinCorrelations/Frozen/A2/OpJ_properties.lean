module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.OpJ_properties

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `J` is self-adjoint, has norm one, and preserves the sum of the two spins (lines 218-219). -/
theorem opJ_properties : opJ.IsHermitian ∧ ‖opJ‖ = 1 ∧ PreservesMagnetization opJ :=
  by exact SpinCorrelations.Provider.opJ_properties

end SpinCorrelations

end
