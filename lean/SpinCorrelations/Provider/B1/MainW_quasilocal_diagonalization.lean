module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.B1.MainW_quasilocal_diagonalization_sharp

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_quasilocal_diagonalization`. -/
theorem Provider.mainW_quasilocal_diagonalization {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Disorder n → Op n,
      ∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (mainW 0) γ α (1 / 6) 2.001 (badEvent γ) U :=
  let ⟨U, h, _⟩ := mainW_quasilocal_diagonalization_sharp hγ hγ8 hn
  ⟨U, h⟩

end SpinCorrelations

end
