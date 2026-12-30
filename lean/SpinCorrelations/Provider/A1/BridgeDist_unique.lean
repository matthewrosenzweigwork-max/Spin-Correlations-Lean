module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.bridgeDist_unique`. -/
theorem Provider.bridgeDist_unique {m m' r r' : ℕ} (hr : r ∈ bridgeDist m) (hr' : r' ∈ bridgeDist m')
    (h : wordLen m + r = wordLen m' + r') : m = m' := by
  simp only [bridgeDist, Finset.mem_Ico, wordLen] at *
  rcases lt_trichotomy m m' with hlt | rfl | hlt
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show m + 1 ≤ m' from hlt)
    omega
  · rfl
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show m' + 1 ≤ m from hlt)
    omega

end SpinCorrelations

end
