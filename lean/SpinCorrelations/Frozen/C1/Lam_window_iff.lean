module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Provider.C1.Lam_window_iff

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- For fixed `λ > 0` the condition `2^{14-3r} ≤ λ` is `r ≥ (log₂(1/λ) + 14)/3`, so (1.6) holds at all
distances `r ≥ max{256, (log₂(1/λ)+14)/3}` (lines 270-273). -/
theorem lam_window_iff {lam : ℝ} (h0 : 0 < lam) (r : ℕ) :
    (Real.logb 2 (1 / lam) + 14) / 3 ≤ r ↔ (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam :=
  by exact SpinCorrelations.Provider.lam_window_iff h0 r

end SpinCorrelations

end
