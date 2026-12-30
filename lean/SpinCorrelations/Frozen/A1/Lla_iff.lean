module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Lla_iff

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The clause on subintervals in `LLA` is automatic for translation-covariant interactions
(lines 152-155): full LLA is exactly the displayed bound (1.2). -/
theorem lla_iff (W : Interaction) (γ : ℝ) :
    LLA W γ ↔ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ C₀ ^ n * ε ^ ν :=
  by exact SpinCorrelations.Provider.lla_iff W γ

end SpinCorrelations

end
