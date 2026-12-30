module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Measurable_gap_hamiltonian

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `g_n = gap(H_n)` is a measurable function of the disorder (lines 144-148), so the events `{g_n < ε}`
are measurable. -/
theorem measurable_gap_hamiltonian {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ) :
    Measurable fun ω : Disorder n => gap (hamiltonian W γ ω) :=
  by exact SpinCorrelations.Provider.measurable_gap_hamiltonian hW γ n

end SpinCorrelations

end
