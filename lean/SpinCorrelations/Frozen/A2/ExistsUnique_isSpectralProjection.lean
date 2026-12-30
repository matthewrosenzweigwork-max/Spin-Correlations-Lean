module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.ExistsUnique_isSpectralProjection

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For Hermitian `A` there is exactly one spectral projection, and it is an orthogonal projection
(line 528). -/
theorem existsUnique_isSpectralProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (S : Set ℝ) :
    ∃! P : Matrix ι ι ℂ, IsSpectralProjection A S P ∧ P.IsHermitian ∧ P * P = P :=
  by exact SpinCorrelations.Provider.existsUnique_isSpectralProjection hA S

end SpinCorrelations

end
