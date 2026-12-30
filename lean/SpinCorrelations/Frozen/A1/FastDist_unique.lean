module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.FastDist_unique

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- In the fast family the sets of bridge lengths are disjoint as `j` varies (lines 1772-1774). -/
theorem fastDist_unique {j j' r r' : ℕ} (hr : r ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)))
    (hr' : r' ∈ Finset.Ico (2 ^ j') (2 ^ (j' + 1)))
    (h : wordLen (j ^ 2) + r = wordLen (j' ^ 2) + r') : j = j' :=
  by exact SpinCorrelations.Provider.fastDist_unique hr hr' h

end SpinCorrelations

end
