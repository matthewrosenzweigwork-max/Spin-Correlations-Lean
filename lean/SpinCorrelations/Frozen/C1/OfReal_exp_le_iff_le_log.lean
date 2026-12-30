module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Provider.C1.OfReal_exp_le_iff_le_log

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- The logarithmic form of a lower bound in `[0,∞]`, with `log ∞ = ∞` (line 373). -/
theorem ofReal_exp_le_iff_le_log (a : ℝ) (x : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp a) ≤ x ↔ (a : EReal) ≤ ENNReal.log x :=
  by exact SpinCorrelations.Provider.ofReal_exp_le_iff_le_log a x

end SpinCorrelations

end
