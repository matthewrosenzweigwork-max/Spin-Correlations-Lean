module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.DiagonalStructureOn.diagonalStructure`. -/
theorem Provider.DiagonalStructureOn.diagonalStructure {W : Interaction} {γ c C C₁ : ℝ} {C₂ : ℝ → ℝ} {s : Set ℝ} {n : ℕ}
    {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n} (h : DiagonalStructureOn W γ s C₁ C₂ B U)
    (hc : c ∈ s) (h₁ : C₁ ≤ C) (h₂ : C₂ c ≤ C) : DiagonalStructure W γ c C B U := by
  obtain ⟨D, E, hD, hE, h⟩ := h
  refine ⟨D, E, hD, hE, h.mono fun ω hω => ⟨hω.1, fun J hJ => ?_, hω.2.2.1, fun x =>
    (hω.2.2.2 c hc x).trans h₂⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := hω.2.1 J hJ
  exact ⟨a1, a2, a3, a4.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))⟩

end SpinCorrelations

end
