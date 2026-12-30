module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.Exists_obstruction_data

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- The hypotheses of Proposition 1.2 can be met for every `n`, `c`, `α`, with a finite `C_n`: no events, a
measurable diagonalization, and only the full interval in (1.9). The two assumptions on `W` (self-adjoint matrices,
almost surely simple spectrum) hold for `mainW` and `fastW`. -/
theorem exists_obstruction_data {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) {γ c α : ℝ}
    (hγ : 0 < γ) {n : ℕ} (hs : ∀ᵐ ω ∂disorderMeasure n, (hamiltonian W γ ω).charpoly.roots.Nodup) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
      (A : ℕ → Interval n → Disorder n → Op n) (C : ℝ),
      CoverCondition γ α c B ∧ IsMeasurableDiagonalization W γ U ∧
        TranslateLocality γ c B U A fun _ => ENNReal.ofReal C :=
  by exact SpinCorrelations.Provider.exists_obstruction_data hW hγ hs

end SpinCorrelations

end
