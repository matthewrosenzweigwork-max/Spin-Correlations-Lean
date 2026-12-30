module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.OpJ_plus_minus

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `J|+,-⟩ = i|-,+⟩` (line 213). -/
theorem opJ_plus_minus : opJ *ᵥ ket ![true, false] = Complex.I • ket ![false, true] :=
  by exact SpinCorrelations.Provider.opJ_plus_minus

end SpinCorrelations

end
