module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Map_amplitude

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Each `ξ_I` is uniform on `[0,1]` (lines 140-141). -/
theorem map_amplitude (n : ℕ) (I : Interval n) :
    (disorderMeasure n).map (fun ω => amplitude ω I) = volume.restrict (Set.Icc 0 1) :=
  by exact SpinCorrelations.Provider.map_amplitude n I

end SpinCorrelations

end
