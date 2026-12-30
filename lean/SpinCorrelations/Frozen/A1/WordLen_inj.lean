module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.WordLen_inj

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Different `m` have words of different lengths, so rule 1 applies for at most one `m`
(lines 617-618). -/
theorem wordLen_inj {m m' : ℕ} (h : wordLen m = wordLen m') : m = m' :=
  by exact SpinCorrelations.Provider.wordLen_inj h

end SpinCorrelations

end
