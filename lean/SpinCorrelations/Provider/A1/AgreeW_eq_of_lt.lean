module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.agreeW_eq_of_lt`. -/
theorem Provider.agreeW_eq_of_lt {R ℓ : ℕ} (h : R < ℓ) (lam : ℝ) : agreeW R lam ℓ = mainW lam ℓ := by
  match ℓ, h with
  | 1, _ => rfl
  | 2, _ => rfl
  | ℓ + 3, h => simp [agreeW, mainW, Nat.not_le.mpr h]

end SpinCorrelations

end
