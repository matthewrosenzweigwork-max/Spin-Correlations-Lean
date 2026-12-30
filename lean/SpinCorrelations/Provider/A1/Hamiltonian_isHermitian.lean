module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.PlaceAt_conjTranspose

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.hamiltonian_isHermitian`. -/
theorem Provider.hamiltonian_isHermitian {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) : (hamiltonian W γ ω).IsHermitian := by
  have hZ : ∀ x : Fin n, (pauliZ x)ᴴ = pauliZ x := fun x => by
    simp [pauliZ, diagonal_conjTranspose, Pi.star_def]
  have hP : ∀ I : Interval n, (I.place (W I.len))ᴴ = I.place (W I.len) := fun I => by
    rw [Interval.place, placeAt_conjTranspose, (hW _).eq]
  simp [IsHermitian, hamiltonian, conjTranspose_sum, hZ, hP]

end SpinCorrelations

end
