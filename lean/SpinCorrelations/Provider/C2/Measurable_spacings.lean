module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.SpacingMeasurable

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.measurable_spacings`. -/
theorem Provider.measurable_spacings (m : ℕ) :
    (Measurable fun p : (Fin m → ℝ) × ℝ => sMin (matM p.1 p.2)) ∧
      Measurable fun p : (Fin m → ℝ) × ℝ => gap (opK p.1 p.2) := by
  have h1 : Measurable fun p : (Fin m → ℝ) × ℝ => matM p.1 p.2 := measurable_matM measurable_fst measurable_snd
  exact ⟨measurable_sMin h1, measurable_gap (measurable_opK measurable_fst measurable_snd) fun p => opK_isHermitian p.1 p.2⟩

end SpinCorrelations

end
