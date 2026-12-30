module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Provider.A1.Eight_le_log

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For `r ≥ 256` the word index `m = ⌊log₂ r⌋` of assertion (3) is at least `8`, so `k ≥ 42` and `J_{x+r}`
fits in the chain (lines 243-246). -/
theorem eight_le_log {r : ℕ} (hr : 256 ≤ r) : 8 ≤ Nat.log 2 r :=
  by exact SpinCorrelations.Provider.eight_le_log hr

end SpinCorrelations

end
