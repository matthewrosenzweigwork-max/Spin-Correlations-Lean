module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C2.Measurable_spacings

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The two spacings are measurable functions of `(v,t)`, so the events in Proposition 2.2 are events (lines
802-806). -/
theorem measurable_spacings (m : ℕ) :
    (Measurable fun p : (Fin m → ℝ) × ℝ => sMin (matM p.1 p.2)) ∧
      Measurable fun p : (Fin m → ℝ) × ℝ => gap (opK p.1 p.2) :=
  by exact SpinCorrelations.Provider.measurable_spacings m

end SpinCorrelations

end
