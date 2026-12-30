module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.EigenBasics

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.exists_isEigenbasis`. -/
theorem Provider.exists_isEigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : ∃ ψ, IsEigenbasis A ψ := by
  exact exists_isEigenbasis_aux hA

end SpinCorrelations

end

