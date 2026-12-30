module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.WordZZCov

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.wordZZ_covariance`. -/
theorem Provider.wordZZ_covariance {m : ℕ} (hm : 8 ≤ m) :
    wordZZ m (by omega) *ᵥ (wordIso m *ᵥ pVec m 1) = wordIso m *ᵥ pVec m 1 ∧
      wordZZ m (by omega) *ᵥ (wordIso m *ᵥ qVec m (2 ^ (m - 1))) =
        -(wordIso m *ᵥ qVec m (2 ^ (m - 1))) ∧
      braket (omegaVec m) (omegaVec m) = 1 ∧
      braket (omegaVec m) ((wordZZ m (by omega) ⊗ₖ (1 : Op (wordLen m))) *ᵥ omegaVec m) = 0 ∧
      braket (omegaVec m) (((1 : Op (wordLen m)) ⊗ₖ wordZZ m (by omega)) *ᵥ omegaVec m) = 0 ∧
      cov (omegaVec m) (wordZZ m (by omega) ⊗ₖ (1 : Op (wordLen m)))
        ((1 : Op (wordLen m)) ⊗ₖ wordZZ m (by omega)) = 1 := by
  obtain ⟨h1, h2⟩ := wordZZ_mulVec (m := m) (by omega)
  exact ⟨h1, h2, wordZZ_cov (by omega)⟩

end SpinCorrelations

end

