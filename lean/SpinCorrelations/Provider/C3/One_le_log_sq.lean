module

public import SpinCorrelations.Basis.C3

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.one_le_log_sq`. -/
theorem Provider.one_le_log_sq {r : ℕ} (hr : 4096 ≤ r) : 1 ≤ Nat.log 2 r ^ 2 := by
  have : 12 ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by norm_num) (by simpa using hr)
  exact Nat.one_le_pow _ _ (by omega)

end SpinCorrelations

end
