module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Provider.A2.Finer_spacing_admissible

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For every fixed `p ≥ 1` the choice `s = n^p` is admissible in (2.24) once `n` is large
enough (lines 766-767). -/
theorem finer_spacing_admissible {p : ℝ} (hp : 1 ≤ p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      129 ≤ n ∧ (n : ℝ) ≤ (n : ℝ) ^ p ∧ 4 * ⌈Real.logb 2 ((n : ℝ) ^ p)⌉₊ + 10 ≤ n :=
  by exact SpinCorrelations.Provider.finer_spacing_admissible hp

end SpinCorrelations

end
