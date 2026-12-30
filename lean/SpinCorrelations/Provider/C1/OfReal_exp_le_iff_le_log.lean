module

public import SpinCorrelations.Basis.C1

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.ofReal_exp_le_iff_le_log`. -/
theorem Provider.ofReal_exp_le_iff_le_log (a : ℝ) (x : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp a) ≤ x ↔ (a : EReal) ≤ ENNReal.log x := by
  rw [← EReal.exp_coe, ← EReal.exp_le_exp_iff, ENNReal.exp_log]

end SpinCorrelations

end
