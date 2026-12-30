module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.Signs

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.signSeq_bijOn`. -/
theorem Provider.signSeq_bijOn {m : ℕ} (hm : 2 ≤ m) :
    Set.BijOn (signSeq m) (Set.Icc 1 (2 ^ (m - 1)))
      {s | ∀ i : Fin m, (i : ℕ) = 0 → s i = true} := by
  exact signSeq_bijOn_aux (by omega)

end SpinCorrelations

end

