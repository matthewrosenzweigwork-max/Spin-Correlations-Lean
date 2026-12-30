module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Lib.Prob.Asymptotics

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.tendsto_exp_loglog_sq_div_rpow`. -/
theorem Provider.tendsto_exp_loglog_sq_div_rpow {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Tendsto (fun s : ℝ => Real.exp (C * Real.log (Real.log s) ^ 2) / s ^ α) atTop (𝓝 0) := by
  exact tendsto_exp_loglog_sq_div_rpow_aux C hα

end SpinCorrelations

end

