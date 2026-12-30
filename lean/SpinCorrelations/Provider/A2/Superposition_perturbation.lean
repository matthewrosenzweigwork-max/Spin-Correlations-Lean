module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.Superposition

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.superposition_perturbation`. -/
theorem Provider.superposition_perturbation (γ : ℝ) {n : ℕ} (ω : Disorder n) (σ τ : Config n)
    (hne : σ ≠ τ) :
    ∃ H' : Op n, H'.IsHermitian ∧
      H' *ᵥ superposition σ τ true = (freeEnergy ω σ : ℂ) • superposition σ τ true ∧
      H' *ᵥ superposition σ τ false = (freeEnergy ω τ : ℂ) • superposition σ τ false ∧
      (∀ ρ, ρ ≠ σ → ρ ≠ τ → H' *ᵥ ket ρ = (freeEnergy ω ρ : ℂ) • ket ρ) ∧
      ‖H' - hamiltonian freeW γ ω‖ ≤ |freeEnergy ω σ - freeEnergy ω τ| := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := superposition_hamiltonian γ ω hne
  exact ⟨_, h1, h2, h3, h4, h5.le.trans h6⟩

end SpinCorrelations

end
