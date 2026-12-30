module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.MainW_unbounded_range

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 66-67 and 198: the interactions `W(λ)` have unbounded range, at `λ = 0` and at `λ > 0`. For every
`λ ∈ [0,1]` and every `N` there is a length `ℓ > N` such that `W_ℓ(λ)` acts on all of its `ℓ` sites, i.e. is not
supported in any smaller set; in particular it is not zero. Same form as `fastW_unbounded_range`. -/
theorem mainW_unbounded_range {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ∀ S : Finset (Fin ℓ), SupportedIn S (mainW lam ℓ) → S = Finset.univ :=
  by exact SpinCorrelations.Provider.mainW_unbounded_range h0 h1 N

end SpinCorrelations

end
