module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.map_field`. -/
theorem Provider.map_field (n : ℕ) (x : Fin n) :
    (disorderMeasure n).map (fun ω => field ω x) = volume.restrict (Set.Icc 0 1) :=
  (unitInterval.measurePreserving_subtypeVal.comp
    (measurePreserving_eval (fun _ : Fin n ⊕ Interval n => (volume : Measure unitInterval))
      (Sum.inl x))).map_eq

end SpinCorrelations

end
