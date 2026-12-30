module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Free_eigenvectors

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Without interactions, almost surely every normalized eigenvector is a phase times a vector of the
spin basis, hence a product state, and `Cov(A,B) = 0` for all observables with disjoint supports
(lines 93-96). -/
theorem free_eigenvectors (γ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, ∀ ψ : Config n → ℂ, braket ψ ψ = 1 →
      (∃ E : ℝ, hamiltonian freeW γ ω *ᵥ ψ = (E : ℂ) • ψ) →
        (∃ (σ : Config n) (c : ℂ), ‖c‖ = 1 ∧ ψ = c • ket σ) ∧
          ∀ (S T : Finset (Fin n)) (A B : Op n), Disjoint S T → SupportedIn S A → SupportedIn T B →
            cov ψ A B = 0 :=
  by exact SpinCorrelations.Provider.free_eigenvectors γ n

end SpinCorrelations

end
