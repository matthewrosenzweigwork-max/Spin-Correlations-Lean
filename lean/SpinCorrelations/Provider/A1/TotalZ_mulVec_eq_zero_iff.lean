module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.totalZ_mulVec_eq_zero_iff`. -/
theorem Provider.totalZ_mulVec_eq_zero_iff {n : ℕ} (ψ : Config n → ℂ) :
    totalZ n *ᵥ ψ = 0 ↔ ∀ σ, magnetization σ ≠ 0 → ψ σ = 0 := by
  have key : ∀ σ, (totalZ n *ᵥ ψ) σ = (magnetization σ : ℂ) * ψ σ := fun σ => by
    simp [totalZ, pauliZ, Matrix.sum_mulVec, Matrix.mulVec_diagonal, magnetization, Finset.sum_mul]
  constructor
  · intro h σ hσ
    have := congrFun h σ
    rw [key] at this
    simpa [hσ] using this
  · intro h
    ext σ
    rw [key]
    by_cases hσ : magnetization σ = 0 <;> simp [hσ, h σ]

end SpinCorrelations

end
