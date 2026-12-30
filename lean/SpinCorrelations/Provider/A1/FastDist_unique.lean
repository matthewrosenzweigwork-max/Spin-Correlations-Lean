module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.fastDist_unique`. -/
theorem Provider.fastDist_unique {j j' r r' : ℕ} (hr : r ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)))
    (hr' : r' ∈ Finset.Ico (2 ^ j') (2 ^ (j' + 1)))
    (h : wordLen (j ^ 2) + r = wordLen (j' ^ 2) + r') : j = j' := by
  simp only [Finset.mem_Ico, wordLen] at *
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show j + 1 ≤ j' from hlt)
    have := Nat.pow_le_pow_left hlt.le 2
    omega
  · rfl
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show j' + 1 ≤ j from hlt)
    have := Nat.pow_le_pow_left hlt.le 2
    omega

end SpinCorrelations

end
