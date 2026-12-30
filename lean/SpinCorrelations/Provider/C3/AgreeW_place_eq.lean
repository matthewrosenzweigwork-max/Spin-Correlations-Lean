module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.AgreeW_eq_of_le

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.agreeW_place_eq`. -/
theorem Provider.agreeW_place_eq (R : ℕ) {n : ℕ} (I : Interval n) (hI : I.len ≤ R) (lam lam' : ℝ) :
    I.place (agreeW R lam I.len) = I.place (agreeW R lam' I.len) := by
  rw [agreeW_eq_of_le hI, agreeW_eq_of_le hI]

end SpinCorrelations

end
