module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.wordLen_le_two_pow`. -/
theorem Provider.wordLen_le_two_pow {m : ℕ} (hm : 8 ≤ m) : wordLen m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => unfold wordLen at *; rw [pow_succ]; omega

end SpinCorrelations

end
