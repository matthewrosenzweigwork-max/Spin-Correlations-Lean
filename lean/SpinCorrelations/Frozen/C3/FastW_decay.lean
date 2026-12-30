module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C3.FastW_decay

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 1752-1758: one family, not depending on `p`, with
`e^{ℓ^p} sup_{λ ∈ [0,1]} ‖W_ℓ(λ)‖ → 0` as `ℓ → ∞` for every `p > 0`. The norms are bounded, so the supremum is a
genuine one. -/
theorem fastW_decay :
    (∀ ℓ : ℕ, BddAbove (Set.range fun lam : unitInterval => ‖fastW lam ℓ‖)) ∧
      ∀ p : ℝ, 0 < p →
        Tendsto (fun ℓ : ℕ => Real.exp ((ℓ : ℝ) ^ p) * ⨆ lam : unitInterval, ‖fastW lam ℓ‖)
          atTop (𝓝 0) :=
  by exact SpinCorrelations.Provider.fastW_decay

end SpinCorrelations

end
