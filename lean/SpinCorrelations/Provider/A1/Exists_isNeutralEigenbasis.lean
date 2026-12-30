module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.EigenBasics

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.exists_isNeutralEigenbasis`. -/
theorem Provider.exists_isNeutralEigenbasis {n : ℕ} {A : Op n} (hA : A.IsHermitian)
    (hM : PreservesMagnetization A) : ∃ ψ, IsNeutralEigenbasis A ψ := by
  exact exists_isNeutralEigenbasis_aux hA hM

end SpinCorrelations

end

