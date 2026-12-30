module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.SpacingExponent

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.centralSpacing_exponent`. -/
theorem Provider.centralSpacing_exponent {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {m : ℕ} (hm : 8 ≤ m) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (n a : ℕ) (h : a + wordLen m ≤ n) (ε : ℝ), 0 < ε → ε < ε₀ →
        c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤
            (disorderMeasure n).real {ω | 2 * sMin (matM (effField γ ω m a h)
              (γ ^ wordLen m * wordAmplitude ω m a h)) < ε} ∧
          (disorderMeasure n).real {ω | 2 * sMin (matM (effField γ ω m a h)
              (γ ^ wordLen m * wordAmplitude ω m a h)) < ε} ≤
            C * ε ^ ((m : ℝ) / 2 ^ (m - 1)) := by
  exact centralSpacing_exponent_aux hγ hγ8 (by omega)

end SpinCorrelations

end

