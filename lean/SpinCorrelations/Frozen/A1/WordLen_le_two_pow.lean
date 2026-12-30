module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.WordLen_le_two_pow

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The two ends of a bridge are disjoint in the main family: `k_m ≤ 2^m` for `m ≥ 8`
(lines 569-570, 613). -/
theorem wordLen_le_two_pow {m : ℕ} (hm : 8 ≤ m) : wordLen m ≤ 2 ^ m :=
  by exact SpinCorrelations.Provider.wordLen_le_two_pow hm

end SpinCorrelations

end
