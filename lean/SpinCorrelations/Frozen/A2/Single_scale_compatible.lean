module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Provider.A2.Single_scale_compatible

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For one prescribed `v ∈ (0,1)` and constants `ν, c₄ > 0` depending on it, the proposed upper bound is
not below the lower bound of (1.4) at `a = |log v|`, where `e^{-an} = v^n` (lines 784-786). So (1.4) does
not contradict such an estimate. This compares two numbers; it does not say that the estimate holds. -/
theorem single_scale_compatible {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    ∃ ν c₄ : ℝ, 0 < ν ∧ 0 < c₄ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∀ n : ℕ, 129 ≤ n →
      Real.exp (-(|Real.log v| * n)) = v ^ n ∧
      Real.exp (-(15 * (1 + |Real.log v| + |Real.log γ|) * Real.log n ^ 2)) ≤
        v ^ (ν * (1 + c₄ * Real.log n ^ 2)) :=
  by exact SpinCorrelations.Provider.single_scale_compatible hv hv1

end SpinCorrelations

end
