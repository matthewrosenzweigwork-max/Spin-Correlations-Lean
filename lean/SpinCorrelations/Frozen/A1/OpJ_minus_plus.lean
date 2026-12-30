module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.OpJ_minus_plus

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `J|-,+⟩ = -i|+,-⟩` (line 213). -/
theorem opJ_minus_plus : opJ *ᵥ ket ![false, true] = (-Complex.I) • ket ![true, false] :=
  by exact SpinCorrelations.Provider.opJ_minus_plus

end SpinCorrelations

end
