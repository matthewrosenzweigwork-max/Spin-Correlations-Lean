module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.PlaceAt_conjTranspose

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Translation commutes with the adjoint (line 139). -/
theorem placeAt_conjTranspose (n a : ℕ) {ℓ : ℕ} (h : a + ℓ ≤ n) (A : Op ℓ) :
    (placeAt n a h A)ᴴ = placeAt n a h Aᴴ :=
  by exact SpinCorrelations.Provider.placeAt_conjTranspose n a h A

end SpinCorrelations

end
