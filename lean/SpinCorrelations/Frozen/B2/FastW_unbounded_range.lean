module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.FastW_unbounded_range

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The fast family has unbounded range: for every `λ ∈ [0,1]` and every `N` there is a length `ℓ > N` such
that `W_ℓ(λ)` acts on all of its `ℓ` sites, i.e. is not supported in any smaller set; in particular it is not
zero (lines 1839-1840). -/
theorem fastW_unbounded_range {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ∀ S : Finset (Fin ℓ), SupportedIn S (fastW lam ℓ) → S = Finset.univ :=
  by exact SpinCorrelations.Provider.fastW_unbounded_range h0 h1 N

end SpinCorrelations

end
