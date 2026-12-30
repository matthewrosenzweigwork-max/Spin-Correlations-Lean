module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.WellFormed

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.agreeW_wellFormed`. -/
theorem Provider.agreeW_wellFormed (R : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ℓ : ℕ) :
    IsRealSymm (agreeW R lam ℓ) ∧ ‖agreeW R lam ℓ‖ ≤ 1 ∧
      PreservesMagnetization (agreeW R lam ℓ) := by
  rw [agreeW_eq]
  have h := (agreeFamily R lam).toW_symmetry ℓ
  exact ⟨h.1, (agreeFamily R lam).norm_toW_le (agreeFamily_bridgeLeOne R h0 h1) ℓ, h.2.1⟩

end SpinCorrelations

end

