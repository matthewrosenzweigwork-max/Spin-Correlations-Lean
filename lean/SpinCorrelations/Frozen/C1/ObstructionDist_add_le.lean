module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.ObstructionDist_add_le

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- With `x = 10` the two words fit: `I_L` starts at the first site and `I_R` ends at `r + k ≤ n`
(lines 1503-1504). -/
theorem obstructionDist_add_le {n : ℕ} (h : 0 < obstructionDist n) :
    obstructionDist n + obstructionWordLen n ≤ n :=
  by exact SpinCorrelations.Provider.obstructionDist_add_le h

end SpinCorrelations

end
