module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C2.CentralSpacing_exponent

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 922-925: (2.26) holds for the spacing `2 s_min(M)` of the two central eigenvalues of `K` with
the parameters (2.16) of a word interval in the chain. The constants depend only on `m` and `γ`, not on
the length `n` of the chain or on the position `a` of the word. -/
theorem centralSpacing_exponent {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {m : ℕ} (hm : 8 ≤ m) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (n a : ℕ) (h : a + wordLen m ≤ n) (ε : ℝ), 0 < ε → ε < ε₀ →
        c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤
            (disorderMeasure n).real {ω | 2 * sMin (matM (effField γ ω m a h)
              (γ ^ wordLen m * wordAmplitude ω m a h)) < ε} ∧
          (disorderMeasure n).real {ω | 2 * sMin (matM (effField γ ω m a h)
              (γ ^ wordLen m * wordAmplitude ω m a h)) < ε} ≤
            C * ε ^ ((m : ℝ) / 2 ^ (m - 1)) :=
  by exact SpinCorrelations.Provider.centralSpacing_exponent hγ hγ8 hm

end SpinCorrelations

end
