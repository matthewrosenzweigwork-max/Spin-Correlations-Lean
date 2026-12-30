module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Provider.A2.Tendsto_rpow_mul_exp_neg_log_sq

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- The numbers `exp[-K (log s)²]`, the form of the lower bounds in (1.6) with `s = r` and in (1.4) with
`s = n`, are eventually below every inverse power of `s` (lines 287-288, 330-333). This compares numbers
only and asserts nothing about correlations or spacings. -/
theorem tendsto_rpow_mul_exp_neg_log_sq {K : ℝ} (hK : 0 < K) (p : ℝ) :
    Tendsto (fun s : ℝ => s ^ p * Real.exp (-(K * Real.log s ^ 2))) atTop (𝓝 0) :=
  by exact SpinCorrelations.Provider.tendsto_rpow_mul_exp_neg_log_sq hK p

end SpinCorrelations

end
