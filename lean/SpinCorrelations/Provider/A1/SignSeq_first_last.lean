module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.Signs

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.signSeq_first_last`. -/
theorem Provider.signSeq_first_last {m : ℕ} (hm : 2 ≤ m) :
    signSeq m 1 = signFirst m ∧ signSeq m (2 ^ (m - 1)) = signLast m := by
  exact signSeq_first_last_aux hm

end SpinCorrelations

end

