module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.EigenBasics

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.gap_eq_iInf`. -/
theorem Provider.gap_eq_iInf {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    gap A = ⨅ p : {p : ι × ι // p.1 ≠ p.2}, |hA.eigenvalues p.1.1 - hA.eigenvalues p.1.2| := by
  exact gap_eq_iInf_aux hA

end SpinCorrelations

end

