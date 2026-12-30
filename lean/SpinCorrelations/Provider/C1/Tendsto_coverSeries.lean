module

public import SpinCorrelations.Lib.Rot.Cover
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.tendsto_coverSeries`. -/
theorem Provider.tendsto_coverSeries {α c : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun γ => coverSeries γ α c) (𝓝[>] 0) (𝓝 0) := by
  exact tendsto_coverSeries_zero hc hα

end SpinCorrelations

end
