module

public import SpinCorrelations.Basis.B1

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.summable_mul_rpow_one_sub`. -/
theorem Provider.summable_mul_rpow_one_sub {γ c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : c < 1) :
    Summable (fun j : ℕ => (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) := by
  have h1 : γ ^ (1 - c) < 1 := Real.rpow_lt_one hγ.le hγ1 (by linarith)
  have h0 : 0 ≤ γ ^ (1 - c) := Real.rpow_nonneg hγ.le _
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖γ ^ (1 - c)‖ < 1 by rwa [Real.norm_of_nonneg h0])
  simpa only [pow_one, Real.rpow_mul hγ.le, Real.rpow_natCast] using h

end SpinCorrelations

end
