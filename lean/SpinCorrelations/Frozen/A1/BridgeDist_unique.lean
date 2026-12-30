module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.BridgeDist_unique

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The sets `k_m + 𝒟_m` are disjoint, so rule 2 applies for at most one `m` (lines 617-618). -/
theorem bridgeDist_unique {m m' r r' : ℕ} (hr : r ∈ bridgeDist m) (hr' : r' ∈ bridgeDist m')
    (h : wordLen m + r = wordLen m' + r') : m = m' :=
  by exact SpinCorrelations.Provider.bridgeDist_unique hr hr' h

end SpinCorrelations

end
