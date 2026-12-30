module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Exists_isEigenbasis

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- An orthonormal eigenbasis exists for every self-adjoint matrix (lines 209-210). -/
theorem exists_isEigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : ∃ ψ, IsEigenbasis A ψ :=
  by exact SpinCorrelations.Provider.exists_isEigenbasis hA

end SpinCorrelations

end
