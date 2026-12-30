module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.DiagonalChain

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.diagonal_lla`. -/
theorem Provider.diagonal_lla {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (hdiag : ∀ ℓ, (W ℓ).IsDiag)
    (γ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ 4 ^ n * ε) ∧
    (∀ (n : ℕ) (J : Interval n) (ε : ℝ), 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonianOn W γ J ω) < ε} ≤ 4 ^ J.len * ε) ∧
    LLA W γ := by
  exact ⟨fun n hn ε hε => prob_gap_lt_le hdiag γ hn hε,
    fun n J ε hε => prob_gapOn_lt_le hdiag γ J hε, diagonal_lla_aux hdiag γ⟩

end SpinCorrelations

end

