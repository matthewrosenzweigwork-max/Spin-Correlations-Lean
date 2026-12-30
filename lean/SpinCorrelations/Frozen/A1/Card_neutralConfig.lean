module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Card_neutralConfig

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For `n` even the neutral sector has dimension `n.choose (n/2)` (lines 219-220, 1456-1463). In
particular it is at least two for even `n ≥ 2`, where the neutral gap is not a junk value. -/
theorem card_neutralConfig {n : ℕ} (hn : Even n) :
    Fintype.card (NeutralConfig n) = n.choose (n / 2) :=
  by exact SpinCorrelations.Provider.card_neutralConfig hn

end SpinCorrelations

end
