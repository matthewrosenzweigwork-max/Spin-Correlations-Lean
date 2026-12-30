module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C3.AgreeW_family

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The variant keeps the properties of the family listed in the theorem (lines 223-228, 1746-1750): affine in
`λ`, real symmetric magnetization-preserving contractions, `Z` and `Z ⊗ Z` at lengths one and two; at
`λ = 0` it is `W(0)`. -/
theorem agreeW_family (R : ℕ) :
    (∀ (lam : ℝ) (ℓ : ℕ),
      agreeW R lam ℓ = ((1 - lam : ℝ) : ℂ) • agreeW R 0 ℓ + (lam : ℂ) • agreeW R 1 ℓ) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, IsRealSymm (agreeW R lam ℓ) ∧
      ‖agreeW R lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (agreeW R lam ℓ)) ∧
    (∀ lam : ℝ, agreeW R lam 1 = pauliZ 0 ∧ agreeW R lam 2 = pauliZ 0 * pauliZ 1) ∧
    ∀ ℓ : ℕ, agreeW R 0 ℓ = mainW 0 ℓ :=
  by exact SpinCorrelations.Provider.agreeW_family R

end SpinCorrelations

end
