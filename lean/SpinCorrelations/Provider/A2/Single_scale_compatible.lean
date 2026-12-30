module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Lib.Prob.Asymptotics

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.single_scale_compatible`. -/
theorem Provider.single_scale_compatible {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    ∃ ν c₄ : ℝ, 0 < ν ∧ 0 < c₄ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∀ n : ℕ, 129 ≤ n →
      Real.exp (-(|Real.log v| * n)) = v ^ n ∧
      Real.exp (-(15 * (1 + |Real.log v| + |Real.log γ|) * Real.log n ^ 2)) ≤
        v ^ (ν * (1 + c₄ * Real.log n ^ 2)) := by
  exact ⟨1, 1, one_pos, one_pos, fun γ _ _ n hn =>
    ⟨exp_neg_abs_log_mul hv hv1 n, single_scale_compatible_aux hv hv1 γ hn⟩⟩

end SpinCorrelations

end

