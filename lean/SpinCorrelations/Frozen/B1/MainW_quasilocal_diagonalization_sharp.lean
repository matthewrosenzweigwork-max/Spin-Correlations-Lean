module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.MainW_quasilocal_diagonalization_sharp

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Assertion (2) of Theorem 1.1, first half, together with the bounds printed in lines 1040-1054. For one
and the same `U` and the `𝓡` of (3.1), at `λ = 0`, `n ≥ 1`, `0 < γ ≤ 1/8`: the conclusions of DHH Theorem 1 hold
with `c = 1/6`, every `α ∈ (0,1)` and `C = 2.001`; and there is one decomposition of `U† H_n U` with
`‖D_B‖ ≤ |B|/(1-γ)` for the components `B` of `𝓡` and, for **every** `0 < c < 1`,
`sup_x ∑_{I ∋ x, I ⊄ 𝓡} γ^{-c|I|} ‖D_I‖ ≤ ∑_{j ≥ 1} j γ^{(1-c)j}`; the series converges by
`summable_mul_rpow_one_sub`. -/
theorem mainW_quasilocal_diagonalization_sharp {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Disorder n → Op n,
      (∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (mainW 0) γ α (1 / 6) 2.001 (badEvent γ) U) ∧
        DiagonalStructureOn (mainW 0) γ (Set.Ioo 0 1) (1 - γ)⁻¹
          (fun c => ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) (badEvent γ) U :=
  by exact SpinCorrelations.Provider.mainW_quasilocal_diagonalization_sharp hγ hγ8 hn

end SpinCorrelations

end
