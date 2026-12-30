module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.SureCover

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Lines 396-405: if `n ≥ 2` and `u = γ^c ≥ 2^{-1/2}`, the events `sureCoverEvent u` satisfy (1.8) for every
`α ∈ (0,1)`, and the random set is the whole chain, `𝓡_n = [1,n]`, for every realization. -/
theorem sureCover {γ c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hu : (√2)⁻¹ ≤ γ ^ c) {n : ℕ}
    (hn : 2 ≤ n) :
    (∀ α : ℝ, 0 < α → α < 1 → CoverCondition γ α c (sureCoverEvent (n := n) (γ ^ c))) ∧
      ∀ ω : Disorder n, coveredSites (sureCoverEvent (γ ^ c)) ω = Finset.univ :=
  by exact SpinCorrelations.Provider.sureCover hγ hγ1 hc hu hn

end SpinCorrelations

end
