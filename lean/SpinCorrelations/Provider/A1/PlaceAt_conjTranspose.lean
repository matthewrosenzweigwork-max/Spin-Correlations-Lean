module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.placeAt_conjTranspose`. -/
theorem Provider.placeAt_conjTranspose (n a : ℕ) {ℓ : ℕ} (h : a + ℓ ≤ n) (A : Op ℓ) :
    (placeAt n a h A)ᴴ = placeAt n a h Aᴴ := by
  ext σ τ
  simp only [conjTranspose_apply, placeAt]
  by_cases hc : ∀ x : Fin n, (x : ℕ) < a ∨ a + ℓ ≤ x → σ x = τ x
  · rw [ite_eq_left hc, ite_eq_left fun x hx => (hc x hx).symm]
  · rw [ite_eq_right hc, ite_eq_right fun h' => hc fun x hx => (h' x hx).symm, star_zero]

end SpinCorrelations

end
