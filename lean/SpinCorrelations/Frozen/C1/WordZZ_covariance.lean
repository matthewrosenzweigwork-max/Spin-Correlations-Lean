module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.WordZZ_covariance

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Lines 1490-1491: `Z_{a_1} Z_{a_2}` has the eigenvalues `+1` on `p_1` and `-1` on `q_D`, so in the unit
vector `Ω_m` the two observables, one on each word, have mean zero and covariance `+1`. -/
theorem wordZZ_covariance {m : ℕ} (hm : 8 ≤ m) :
    wordZZ m (by omega) *ᵥ (wordIso m *ᵥ pVec m 1) = wordIso m *ᵥ pVec m 1 ∧
      wordZZ m (by omega) *ᵥ (wordIso m *ᵥ qVec m (2 ^ (m - 1))) =
        -(wordIso m *ᵥ qVec m (2 ^ (m - 1))) ∧
      braket (omegaVec m) (omegaVec m) = 1 ∧
      braket (omegaVec m) ((wordZZ m (by omega) ⊗ₖ (1 : Op (wordLen m))) *ᵥ omegaVec m) = 0 ∧
      braket (omegaVec m) (((1 : Op (wordLen m)) ⊗ₖ wordZZ m (by omega)) *ᵥ omegaVec m) = 0 ∧
      cov (omegaVec m) (wordZZ m (by omega) ⊗ₖ (1 : Op (wordLen m)))
        ((1 : Op (wordLen m)) ⊗ₖ wordZZ m (by omega)) = 1 :=
  by exact SpinCorrelations.Provider.wordZZ_covariance hm

end SpinCorrelations

end
