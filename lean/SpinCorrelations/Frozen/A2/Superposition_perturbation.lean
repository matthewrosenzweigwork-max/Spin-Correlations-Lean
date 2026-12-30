module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Superposition_perturbation

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Replacing the eigenvectors `|σ⟩`, `|τ⟩` of the free Hamiltonian by their normalized sum and difference,
with the same eigenvalues and all other eigenvectors kept, changes the Hamiltonian in norm by at most
`|E_σ - E_τ|` (lines 110-113). -/
theorem superposition_perturbation (γ : ℝ) {n : ℕ} (ω : Disorder n) (σ τ : Config n)
    (hne : σ ≠ τ) :
    ∃ H' : Op n, H'.IsHermitian ∧
      H' *ᵥ superposition σ τ true = (freeEnergy ω σ : ℂ) • superposition σ τ true ∧
      H' *ᵥ superposition σ τ false = (freeEnergy ω τ : ℂ) • superposition σ τ false ∧
      (∀ ρ, ρ ≠ σ → ρ ≠ τ → H' *ᵥ ket ρ = (freeEnergy ω ρ : ℂ) • ket ρ) ∧
      ‖H' - hamiltonian freeW γ ω‖ ≤ |freeEnergy ω σ - freeEnergy ω τ| :=
  by exact SpinCorrelations.Provider.superposition_perturbation γ ω σ τ hne

end SpinCorrelations

end
