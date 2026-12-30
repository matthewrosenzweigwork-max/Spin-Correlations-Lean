module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.opJ_equal`. -/
theorem Provider.opJ_equal (b : Bool) : opJ *ᵥ ket ![b, b] = 0 := by
  ext σ
  cases b <;> simp [opJ, ket, ketbra, vecMulVec_apply, Pi.single_apply]

end SpinCorrelations

end
