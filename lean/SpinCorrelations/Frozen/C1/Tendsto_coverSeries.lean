module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.Tendsto_coverSeries

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- For fixed `c`, `α`, `ρ → 0` as `γ ↓ 0` (lines 387-388). -/
theorem tendsto_coverSeries {α c : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun γ => coverSeries γ α c) (𝓝[>] 0) (𝓝 0) :=
  by exact SpinCorrelations.Provider.tendsto_coverSeries hc hα

end SpinCorrelations

end
