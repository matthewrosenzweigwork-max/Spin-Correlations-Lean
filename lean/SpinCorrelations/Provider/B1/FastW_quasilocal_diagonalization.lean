module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.B1.FastW_quasilocal_diagonalization_sharp

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.fastW_quasilocal_diagonalization`. -/
theorem Provider.fastW_quasilocal_diagonalization {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      ∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (fastW 0) γ α (1 / 6) 2.001 B U :=
  let ⟨B, U, h, _⟩ := fastW_quasilocal_diagonalization_sharp hγ hγ8 hn
  ⟨B, U, h⟩

end SpinCorrelations

end
