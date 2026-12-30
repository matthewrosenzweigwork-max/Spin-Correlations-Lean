module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Provider.C3.Tendsto_exp_loglog_sq_div_rpow

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- `exp(C (log log s)²) = o(s^α)` for all `C, α > 0` (lines 1765-1766). -/
theorem tendsto_exp_loglog_sq_div_rpow {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Tendsto (fun s : ℝ => Real.exp (C * Real.log (Real.log s) ^ 2) / s ^ α) atTop (𝓝 0) :=
  by exact SpinCorrelations.Provider.tendsto_exp_loglog_sq_div_rpow hC hα

end SpinCorrelations

end
