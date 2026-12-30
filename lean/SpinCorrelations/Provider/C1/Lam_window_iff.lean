module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Lib.Prob.Asymptotics

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.lam_window_iff`. -/
theorem Provider.lam_window_iff {lam : ℝ} (h0 : 0 < lam) (r : ℕ) :
    (Real.logb 2 (1 / lam) + 14) / 3 ≤ r ↔ (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam := by
  exact lam_window_iff_aux h0 r

end SpinCorrelations

end

