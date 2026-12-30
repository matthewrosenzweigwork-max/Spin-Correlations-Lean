module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.DiagonalStructureOn_singleton

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For a single exponent and equal constants, `DiagonalStructureOn` is `DiagonalStructure`. -/
theorem diagonalStructureOn_singleton {W : Interaction} {γ c C : ℝ} {n : ℕ}
    {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n} :
    DiagonalStructureOn W γ {c} C (fun _ => C) B U ↔ DiagonalStructure W γ c C B U :=
  by exact SpinCorrelations.Provider.diagonalStructureOn_singleton

end SpinCorrelations

end
