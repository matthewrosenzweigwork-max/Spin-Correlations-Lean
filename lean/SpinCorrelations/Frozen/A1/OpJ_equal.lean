module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.OpJ_equal

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `J|+,+⟩ = J|-,-⟩ = 0` (line 214). -/
theorem opJ_equal (b : Bool) : opJ *ᵥ ket ![b, b] = 0 :=
  by exact SpinCorrelations.Provider.opJ_equal b

end SpinCorrelations

end
