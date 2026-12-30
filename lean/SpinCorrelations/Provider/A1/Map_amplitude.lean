module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.map_amplitude`. -/
theorem Provider.map_amplitude (n : ℕ) (I : Interval n) :
    (disorderMeasure n).map (fun ω => amplitude ω I) = volume.restrict (Set.Icc 0 1) :=
  (unitInterval.measurePreserving_subtypeVal.comp
    (measurePreserving_eval (fun _ : Fin n ⊕ Interval n => (volume : Measure unitInterval))
      (Sum.inr I))).map_eq

end SpinCorrelations

end
