module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Free_gap_le

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `n` noninteracting spins have `2^n` eigenvalues in `[-n,n]`, so the minimum spacing is at most
`2n/(2^n - 1)` (lines 117-120). -/
theorem free_gap_le (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Disorder n) :
    (hamiltonian freeW γ ω).charpoly.roots.card = 2 ^ n ∧
      (∀ E ∈ (hamiltonian freeW γ ω).charpoly.roots, E.im = 0 ∧ |E.re| ≤ n) ∧
      gap (hamiltonian freeW γ ω) ≤ 2 * n / (2 ^ n - 1) :=
  by exact SpinCorrelations.Provider.free_gap_le γ hn ω

end SpinCorrelations

end
