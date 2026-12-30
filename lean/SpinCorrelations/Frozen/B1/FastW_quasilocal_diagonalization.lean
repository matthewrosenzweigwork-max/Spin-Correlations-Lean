module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.FastW_quasilocal_diagonalization

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The conclusions of DHH Theorem 1 for the fast family at `λ = 0`, with the same constants; one `𝓡` and one
`U` serve all `α` (lines 236-238, 1836-1838). Proved from `fastW_quasilocal_diagonalization_sharp`. -/
theorem fastW_quasilocal_diagonalization {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      ∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (fastW 0) γ α (1 / 6) 2.001 B U :=
  by exact SpinCorrelations.Provider.fastW_quasilocal_diagonalization hγ hγ8 hn

end SpinCorrelations

end
