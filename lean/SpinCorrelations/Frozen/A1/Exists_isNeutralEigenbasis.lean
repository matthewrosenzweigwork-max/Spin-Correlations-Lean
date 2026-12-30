module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Exists_isNeutralEigenbasis

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- A neutral eigenbasis exists for every self-adjoint operator preserving the magnetization
(lines 219-220, 253-255). -/
theorem exists_isNeutralEigenbasis {n : ℕ} {A : Op n} (hA : A.IsHermitian)
    (hM : PreservesMagnetization A) : ∃ ψ, IsNeutralEigenbasis A ψ :=
  by exact SpinCorrelations.Provider.exists_isNeutralEigenbasis hA hM

end SpinCorrelations

end
