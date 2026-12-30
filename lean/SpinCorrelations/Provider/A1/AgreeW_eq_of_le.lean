module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.agreeW_eq_of_le`. -/
theorem Provider.agreeW_eq_of_le {R ℓ : ℕ} (h : ℓ ≤ R) (lam : ℝ) : agreeW R lam ℓ = mainW 0 ℓ := by
  match ℓ, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | ℓ + 3, h => simp [agreeW, mainW, h]

end SpinCorrelations

end
