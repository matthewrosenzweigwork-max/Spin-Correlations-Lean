module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.WellFormed

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.fastW_wellFormed`. -/
theorem Provider.fastW_wellFormed {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ℓ : ℕ) :
    IsRealSymm (fastW lam ℓ) ∧ ‖fastW lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (fastW lam ℓ) := by
  rw [fastW_eq]
  have h := (fastFamily lam).toW_symmetry ℓ
  exact ⟨h.1, (fastFamily lam).norm_toW_le (fastFamily_bridgeLeOne h0 h1) ℓ, h.2.1⟩

end SpinCorrelations

end

