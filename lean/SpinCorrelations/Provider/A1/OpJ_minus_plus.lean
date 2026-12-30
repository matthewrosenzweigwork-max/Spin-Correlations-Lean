module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.opJ_minus_plus`. -/
theorem Provider.opJ_minus_plus : opJ *ᵥ ket ![false, true] = (-Complex.I) • ket ![true, false] := by
  ext σ
  by_cases h : σ = ![true, false] <;>
    simp [opJ, ket, ketbra, vecMulVec_apply, Pi.single_apply, h]

end SpinCorrelations

end
