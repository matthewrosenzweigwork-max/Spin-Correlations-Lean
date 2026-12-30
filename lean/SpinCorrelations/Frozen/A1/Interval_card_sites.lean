module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Interval_card_sites

@[expose] public section

namespace SpinCorrelations.Interval

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

/-- `len` counts the sites (line 133). -/
theorem card_sites (I : Interval n) : I.sites.card = I.len :=
  by exact SpinCorrelations.Provider.Interval.card_sites I

end SpinCorrelations.Interval

end
