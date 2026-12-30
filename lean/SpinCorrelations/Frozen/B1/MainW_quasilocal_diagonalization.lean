module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.MainW_quasilocal_diagonalization

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Assertion (2) of Theorem 1.1, first half (lines 236-238, 927-1120): at `λ = 0` the conclusions of
DHH Theorem 1 hold with `c = 1/6`, every `α ∈ (0,1)` and `C = 2.001`, for all `n ≥ 1` and `0 < γ ≤ 1/8`. The
random set is that of (3.1), and one `U` serves all `α`. Proved from
`mainW_quasilocal_diagonalization_sharp`. -/
theorem mainW_quasilocal_diagonalization {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Disorder n → Op n,
      ∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (mainW 0) γ α (1 / 6) 2.001 (badEvent γ) U :=
  by exact SpinCorrelations.Provider.mainW_quasilocal_diagonalization hγ hγ8 hn

end SpinCorrelations

end
