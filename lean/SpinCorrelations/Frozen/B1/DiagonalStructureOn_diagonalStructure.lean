module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.DiagonalStructureOn_diagonalStructure

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `DiagonalStructureOn` gives `DiagonalStructure` for each of its exponents, with any constant that is at least as
large as both. -/
theorem DiagonalStructureOn.diagonalStructure {W : Interaction} {γ c C C₁ : ℝ} {C₂ : ℝ → ℝ} {s : Set ℝ} {n : ℕ}
    {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n} (h : DiagonalStructureOn W γ s C₁ C₂ B U)
    (hc : c ∈ s) (h₁ : C₁ ≤ C) (h₂ : C₂ c ≤ C) : DiagonalStructure W γ c C B U :=
  by exact SpinCorrelations.Provider.DiagonalStructureOn.diagonalStructure h hc h₁ h₂

end SpinCorrelations

end
