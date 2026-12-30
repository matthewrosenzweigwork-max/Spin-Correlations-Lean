module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.SupportedIn_place

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- A translate is supported where it is placed (lines 139, 225). -/
theorem supportedIn_place {n : ℕ} (I : Interval n) (A : Op I.len) :
    SupportedIn I.sites (I.place A) :=
  by exact SpinCorrelations.Provider.supportedIn_place I A

end SpinCorrelations

end
