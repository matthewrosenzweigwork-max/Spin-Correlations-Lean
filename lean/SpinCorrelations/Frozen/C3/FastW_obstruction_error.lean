module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Provider.C3.FastW_obstruction_error

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The error term is `o(n)` (lines 1832-1834). -/
theorem fastW_obstruction_error {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ => Real.exp (5 / α * Real.log (Real.log n) ^ 2) / n) atTop (𝓝 0) :=
  by exact SpinCorrelations.Provider.fastW_obstruction_error hα0 hα1

end SpinCorrelations

end
