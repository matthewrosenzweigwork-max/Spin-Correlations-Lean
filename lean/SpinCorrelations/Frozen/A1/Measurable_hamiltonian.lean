module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Measurable_hamiltonian

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `H_n` depends measurably on the disorder (lines 131-142). -/
theorem measurable_hamiltonian (W : Interaction) (γ : ℝ) (n : ℕ) :
    Measurable fun ω : Disorder n => hamiltonian W γ ω :=
  by exact SpinCorrelations.Provider.measurable_hamiltonian W γ n

end SpinCorrelations

end
