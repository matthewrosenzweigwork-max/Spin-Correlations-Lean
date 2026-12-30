module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Lib.Prob.PlaneCase

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.exponentIntegral_two`. -/
theorem Provider.exponentIntegral_two :
    ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2) = -1) ∧
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2))) = ⊤ ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        ∫ r in η..1, r ^ ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2)) = Real.log (1 / η) := by
  exact exponentIntegral_two_aux

end SpinCorrelations

end

