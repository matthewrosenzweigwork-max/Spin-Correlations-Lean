module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.UnboundedRange

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.mainW_unbounded_range`. -/
theorem Provider.mainW_unbounded_range {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ∀ S : Finset (Fin ℓ), SupportedIn S (mainW lam ℓ) → S = Finset.univ := by
  rw [mainW_eq]
  exact (mainFamily lam).unbounded_range N

end SpinCorrelations

end

