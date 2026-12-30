module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.wordLen_inj`. -/
theorem Provider.wordLen_inj {m m' : ℕ} (h : wordLen m = wordLen m') : m = m' := by
  unfold wordLen at h
  omega

end SpinCorrelations

end
