module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.SpectralProj

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.existsUnique_isSpectralProjection`. -/
theorem Provider.existsUnique_isSpectralProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (S : Set ℝ) :
    ∃! P : Matrix ι ι ℂ, IsSpectralProjection A S P ∧ P.IsHermitian ∧ P * P = P := by
  exact existsUnique_isSpectralProjection_aux hA S

end SpinCorrelations

end

