module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Map_field

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Each `h_x` is uniform on `[0,1]` (lines 140-141). -/
theorem map_field (n : ℕ) (x : Fin n) :
    (disorderMeasure n).map (fun ω => field ω x) = volume.restrict (Set.Icc 0 1) :=
  by exact SpinCorrelations.Provider.map_field n x

end SpinCorrelations

end
