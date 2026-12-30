module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_family

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The defined family has the properties listed in Theorem 1.1 (lines 223-229): affine in `λ`,
independent of `n` and `γ` (by its type), real symmetric magnetization-preserving contractions, `Z` and
`Z ⊗ Z` at lengths one and two. -/
theorem mainW_family :
    (∀ (lam : ℝ) (ℓ : ℕ),
      mainW lam ℓ = ((1 - lam : ℝ) : ℂ) • mainW 0 ℓ + (lam : ℂ) • mainW 1 ℓ) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ,
      IsRealSymm (mainW lam ℓ) ∧ ‖mainW lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (mainW lam ℓ)) ∧
    ∀ lam : ℝ, mainW lam 1 = pauliZ 0 ∧ mainW lam 2 = pauliZ 0 * pauliZ 1 :=
  by exact SpinCorrelations.Provider.mainW_family

end SpinCorrelations

end
