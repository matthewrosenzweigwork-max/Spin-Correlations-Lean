module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.TotalZ_mulVec_eq_zero_iff

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The vectors supported on `NeutralConfig n` are exactly the kernel of `∑ₓ Z_x` (lines 219-220). -/
theorem totalZ_mulVec_eq_zero_iff {n : ℕ} (ψ : Config n → ℂ) :
    totalZ n *ᵥ ψ = 0 ↔ ∀ σ, magnetization σ ≠ 0 → ψ σ = 0 :=
  by exact SpinCorrelations.Provider.totalZ_mulVec_eq_zero_iff ψ

end SpinCorrelations

end
