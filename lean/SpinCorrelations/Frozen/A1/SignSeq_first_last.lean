module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.SignSeq_first_last

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `s^1 = (1,…,1)` and `s^D = (1,-1,1,…,1)`, (2.1), lines 480-483. -/
theorem signSeq_first_last {m : ℕ} (hm : 2 ≤ m) :
    signSeq m 1 = signFirst m ∧ signSeq m (2 ^ (m - 1)) = signLast m :=
  by exact SpinCorrelations.Provider.signSeq_first_last hm

end SpinCorrelations

end
