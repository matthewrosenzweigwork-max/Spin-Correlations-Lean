module

public import SpinCorrelations.Basis.A1

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.eight_le_log`. -/
theorem Provider.eight_le_log {r : ℕ} (hr : 256 ≤ r) : 8 ≤ Nat.log 2 r :=
  Nat.le_log_of_pow_le (by norm_num) (by simpa using hr)

end SpinCorrelations

end
