module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.WordLen_sq_le_two_pow

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The two ends of a bridge are disjoint in the fast family: `k_{j²} ≤ 2^j` for `j ≥ 12`
(lines 1771-1773). -/
theorem wordLen_sq_le_two_pow {j : ℕ} (hj : 12 ≤ j) : wordLen (j ^ 2) ≤ 2 ^ j :=
  by exact SpinCorrelations.Provider.wordLen_sq_le_two_pow hj

end SpinCorrelations

end
