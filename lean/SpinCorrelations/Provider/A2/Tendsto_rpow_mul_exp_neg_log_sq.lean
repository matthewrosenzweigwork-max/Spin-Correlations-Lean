module

public import SpinCorrelations.Basis.A2

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- Proof of `SpinCorrelations.tendsto_rpow_mul_exp_neg_log_sq`. -/
theorem Provider.tendsto_rpow_mul_exp_neg_log_sq {K : ℝ} (hK : 0 < K) (p : ℝ) :
    Tendsto (fun s : ℝ => s ^ p * Real.exp (-(K * Real.log s ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y * (p + -K * y)) atTop atBot :=
    tendsto_id.atTop_mul_atBot₀
      (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hK)))
  refine (Real.tendsto_exp_atBot.comp (h1.comp Real.tendsto_log_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Real.rpow_def_of_pos hs, ← Real.exp_add]
  simp only [Function.comp_apply]
  ring_nf

end SpinCorrelations

end
