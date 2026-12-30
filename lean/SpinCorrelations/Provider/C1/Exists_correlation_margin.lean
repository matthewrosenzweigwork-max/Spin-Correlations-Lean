module

public import SpinCorrelations.Basis.C1

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.exists_correlation_margin`. -/
theorem Provider.exists_correlation_margin (r : ℕ) :
    ∃ n y : ℕ, Even n ∧ 9 ≤ y ∧ y + r + (4 * Nat.log 2 r + 10) ≤ n + 9 :=
  ⟨2 * (r + (4 * Nat.log 2 r + 10)), 9, even_two_mul _, le_rfl, by omega⟩

end SpinCorrelations

end
