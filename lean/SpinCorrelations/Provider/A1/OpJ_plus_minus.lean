module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.opJ_plus_minus`. -/
theorem Provider.opJ_plus_minus : opJ *ᵥ ket ![true, false] = Complex.I • ket ![false, true] := by
  ext σ
  simp [opJ, ket, ketbra, vecMulVec_apply, Pi.single_apply]

end SpinCorrelations

end
