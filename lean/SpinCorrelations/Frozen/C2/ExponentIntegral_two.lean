module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Provider.C2.ExponentIntegral_two

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- For `m = 2` the integral `∫₀¹ r^{i - 1 - m 2^{i-m}} dr` of lines 909-912 at `i = 1` has exponent `-1` and
diverges logarithmically (lines 918-919). -/
theorem exponentIntegral_two :
    ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2) = -1) ∧
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2))) = ⊤ ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        ∫ r in η..1, r ^ ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2)) = Real.log (1 / η) :=
  by exact SpinCorrelations.Provider.exponentIntegral_two

end SpinCorrelations

end
