module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Diagonal_lla

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- If all `W_I` are diagonal in the spin basis, (1.2) holds with `C₀ = 4` and `ν = 1`, also for the
restrictions to subintervals (lines 167-174). -/
theorem diagonal_lla {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (hdiag : ∀ ℓ, (W ℓ).IsDiag)
    (γ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ 4 ^ n * ε) ∧
    (∀ (n : ℕ) (J : Interval n) (ε : ℝ), 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonianOn W γ J ω) < ε} ≤ 4 ^ J.len * ε) ∧
    LLA W γ :=
  by exact SpinCorrelations.Provider.diagonal_lla hW hdiag γ

end SpinCorrelations

end
