module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Placement

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.supportedIn_place`. -/
theorem Provider.supportedIn_place {n : ℕ} (I : Interval n) (A : Op I.len) :
    SupportedIn I.sites (I.place A) := by
  rw [I.sites_eq_block]
  exact supportedIn_placeAt _ A

end SpinCorrelations

end

