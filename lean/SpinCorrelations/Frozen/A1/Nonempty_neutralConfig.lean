module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Nonempty_neutralConfig

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The neutral sector is nontrivial for `n` even (lines 219-220). -/
theorem nonempty_neutralConfig {n : ℕ} (hn : Even n) : Nonempty (NeutralConfig n) :=
  by exact SpinCorrelations.Provider.nonempty_neutralConfig hn

end SpinCorrelations

end
