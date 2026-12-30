module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Provider.C3.One_le_log_sq

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- `⌊log₂ r⌋² ≥ 1` in the range where the fast family has bridges; typing helper for `J_{x+r}`
(lines 1767, 1771-1773). -/
theorem one_le_log_sq {r : ℕ} (hr : 4096 ≤ r) : 1 ≤ Nat.log 2 r ^ 2 :=
  by exact SpinCorrelations.Provider.one_le_log_sq hr

end SpinCorrelations

end
