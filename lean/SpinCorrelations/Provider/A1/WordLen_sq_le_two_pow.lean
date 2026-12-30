module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.wordLen_sq_le_two_pow`. -/
theorem Provider.wordLen_sq_le_two_pow {j : ℕ} (hj : 12 ≤ j) : wordLen (j ^ 2) ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => unfold wordLen at *; rw [pow_succ 2 j]; nlinarith

end SpinCorrelations

end
