module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Provider.C1.Exists_correlation_margin

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- The condition `[x-9, x+r+k-10] ⊆ [1,n]` of (1.6) can be met for every `r`, with `n` even (lines 243-245). -/
theorem exists_correlation_margin (r : ℕ) :
    ∃ n y : ℕ, Even n ∧ 9 ≤ y ∧ y + r + (4 * Nat.log 2 r + 10) ≤ n + 9 :=
  by exact SpinCorrelations.Provider.exists_correlation_margin r

end SpinCorrelations

end
