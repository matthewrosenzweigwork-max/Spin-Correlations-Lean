module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C3.FastW_family

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The fast family has the properties listed in the theorem (lines 223-228), and its range is unbounded: for
every `λ ∈ [0,1]` there are nonzero terms at arbitrarily large lengths (lines 455-457, 1839-1840). -/
theorem fastW_family :
    (∀ (lam : ℝ) (ℓ : ℕ),
      fastW lam ℓ = ((1 - lam : ℝ) : ℂ) • fastW 0 ℓ + (lam : ℂ) • fastW 1 ℓ) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, IsRealSymm (fastW lam ℓ) ∧ ‖fastW lam ℓ‖ ≤ 1 ∧
      PreservesMagnetization (fastW lam ℓ)) ∧
    (∀ lam : ℝ, fastW lam 1 = pauliZ 0 ∧ fastW lam 2 = pauliZ 0 * pauliZ 1) ∧
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ N : ℕ, ∃ ℓ : ℕ, N ≤ ℓ ∧ fastW lam ℓ ≠ 0 :=
  by exact SpinCorrelations.Provider.fastW_family

end SpinCorrelations

end
