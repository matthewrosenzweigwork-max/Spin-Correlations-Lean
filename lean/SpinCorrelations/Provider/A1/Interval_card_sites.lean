module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open SpinCorrelations.Interval
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

/-- Proof of `SpinCorrelations.Interval.card_sites`. -/
theorem Provider.Interval.card_sites (I : Interval n) : I.sites.card = I.len := by
  have h2 : (I.first : ℕ) ≤ I.last := I.le
  simp only [sites, len, Fin.card_Icc]; omega

end SpinCorrelations

end
