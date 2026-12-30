module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Lib.Prob.FastNumerics

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_obstruction_error`. -/
theorem Provider.fastW_obstruction_error {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ => Real.exp (5 / α * Real.log (Real.log n) ^ 2) / n) atTop (𝓝 0) := by
  exact fast_error_little_o (5 / α)

end SpinCorrelations

end

