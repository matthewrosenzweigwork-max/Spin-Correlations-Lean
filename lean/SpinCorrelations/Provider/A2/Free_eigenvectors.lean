module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.FreeEigen

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.free_eigenvectors`. -/
theorem Provider.free_eigenvectors (γ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, ∀ ψ : Config n → ℂ, braket ψ ψ = 1 →
      (∃ E : ℝ, hamiltonian freeW γ ω *ᵥ ψ = (E : ℂ) • ψ) →
        (∃ (σ : Config n) (c : ℂ), ‖c‖ = 1 ∧ ψ = c • ket σ) ∧
          ∀ (S T : Finset (Fin n)) (A B : Op n), Disjoint S T → SupportedIn S A → SupportedIn T B →
            cov ψ A B = 0 := by
  filter_upwards [ae_free_eigenvector γ n] with ω hω ψ h1 hE
  obtain ⟨σ, c, hc, rfl⟩ := hω ψ h1 hE
  exact ⟨⟨σ, c, hc, rfl⟩, fun S T A B hST hA hB => cov_ket_eq_zero σ hc hST hA hB⟩

end SpinCorrelations

end

