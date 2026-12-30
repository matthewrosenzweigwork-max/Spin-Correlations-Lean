module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Gap_eq_iInf

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For a Hermitian matrix `gap` is the minimum of `|E_i - E_j|` over `i ≠ j`, eigenvalues repeated with
multiplicity (lines 144-145). -/
theorem gap_eq_iInf {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    gap A = ⨅ p : {p : ι × ι // p.1 ≠ p.2}, |hA.eigenvalues p.1.1 - hA.eigenvalues p.1.2| :=
  by exact SpinCorrelations.Provider.gap_eq_iInf hA

end SpinCorrelations

end
