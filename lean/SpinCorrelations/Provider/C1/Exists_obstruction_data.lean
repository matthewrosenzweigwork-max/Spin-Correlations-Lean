module

public import SpinCorrelations.Lib.Rot.Data
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.exists_obstruction_data`. -/
theorem Provider.exists_obstruction_data {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) {γ c α : ℝ}
    (hγ : 0 < γ) {n : ℕ} (hs : ∀ᵐ ω ∂disorderMeasure n, (hamiltonian W γ ω).charpoly.roots.Nodup) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
      (A : ℕ → Interval n → Disorder n → Op n) (C : ℝ),
      CoverCondition γ α c B ∧ IsMeasurableDiagonalization W γ U ∧
        TranslateLocality γ c B U A fun _ => ENNReal.ofReal C := by
  obtain ⟨U, hU⟩ := exists_isMeasurableDiagonalization hW γ n
  obtain ⟨hB, A, hA⟩ := emptyCover_locality (c := c) hγ α hU.unitary
  exact ⟨_, U, A, _, hB, hU, hA⟩

end SpinCorrelations

end
