module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Lib.Chain.Families

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.finer_spacing_admissible`. -/
theorem Provider.finer_spacing_admissible {p : ℝ} (hp : 1 ≤ p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      129 ≤ n ∧ (n : ℝ) ≤ (n : ℝ) ^ p ∧ 4 * ⌈Real.logb 2 ((n : ℝ) ^ p)⌉₊ + 10 ≤ n := by
  exact finer_spacing_admissible_aux hp

end SpinCorrelations

end

