module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.Superposition

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.superposition_cov`. -/
theorem Provider.superposition_cov {n : ℕ} (σ τ : Config n) (x y : Fin n) (hxy : x ≠ y) (hx : σ x ≠ τ x)
    (hy : σ y ≠ τ y) (plus : Bool) :
    braket (superposition σ τ plus) (superposition σ τ plus) = 1 ∧
      braket (superposition σ τ plus) (pauliZ x *ᵥ superposition σ τ plus) = 0 ∧
      braket (superposition σ τ plus) (pauliZ y *ᵥ superposition σ τ plus) = 0 ∧
      (pauliZ x * pauliZ y) *ᵥ superposition σ τ plus =
        ((spin (σ x) * spin (σ y) : ℤ) : ℂ) • superposition σ τ plus ∧
      ‖cov (superposition σ τ plus) (pauliZ x) (pauliZ y)‖ = 1 := by
  obtain ⟨h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, -, h4⟩ := superposition_means hx hy plus
  exact ⟨h1, h2.trans h2', h3.trans h3', h4, (cov_superposition hx hy plus).2⟩

end SpinCorrelations

end
