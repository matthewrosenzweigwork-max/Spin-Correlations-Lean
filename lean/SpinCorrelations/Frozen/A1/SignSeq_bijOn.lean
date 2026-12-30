module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.SignSeq_bijOn

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `s^1, …, s^D` enumerates the sign vectors with first coordinate `+1`, once each (lines 480-484). -/
theorem signSeq_bijOn {m : ℕ} (hm : 2 ≤ m) :
    Set.BijOn (signSeq m) (Set.Icc 1 (2 ^ (m - 1)))
      {s | ∀ i : Fin m, (i : ℕ) = 0 → s i = true} :=
  by exact SpinCorrelations.Provider.signSeq_bijOn hm

end SpinCorrelations

end
