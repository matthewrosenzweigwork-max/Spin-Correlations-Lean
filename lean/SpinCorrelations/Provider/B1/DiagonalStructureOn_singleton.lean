module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.diagonalStructureOn_singleton`. -/
theorem Provider.diagonalStructureOn_singleton {W : Interaction} {γ c C : ℝ} {n : ℕ}
    {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n} :
    DiagonalStructureOn W γ {c} C (fun _ => C) B U ↔ DiagonalStructure W γ c C B U := by
  simp only [DiagonalStructureOn, DiagonalStructure, Set.mem_singleton_iff, forall_eq]

end SpinCorrelations

end
