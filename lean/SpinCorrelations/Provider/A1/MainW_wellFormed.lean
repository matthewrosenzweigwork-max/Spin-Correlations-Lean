module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.WellFormed

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_wellFormed`. -/
theorem Provider.mainW_wellFormed {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ℓ : ℕ) :
    IsRealSymm (mainW lam ℓ) ∧ ‖mainW lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (mainW lam ℓ) := by
  rw [mainW_eq]
  have h := (mainFamily lam).toW_symmetry ℓ
  exact ⟨h.1, (mainFamily lam).norm_toW_le (mainFamily_bridgeLeOne h0 h1) ℓ, h.2.1⟩

end SpinCorrelations

end

