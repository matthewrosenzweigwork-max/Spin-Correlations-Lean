module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.CurrentJ

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.opJ_properties`. -/
theorem Provider.opJ_properties : opJ.IsHermitian ∧ ‖opJ‖ = 1 ∧ PreservesMagnetization opJ := by
  exact ⟨opJ_isHermitian, norm_opJ, opJ_preservesMagnetization⟩

end SpinCorrelations

end

