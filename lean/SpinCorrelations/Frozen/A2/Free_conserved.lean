module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Free_conserved

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Without interactions each `Z_x` is conserved (lines 91-93). -/
theorem free_conserved (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ) (x : Fin n) :
    heisenberg (hamiltonian freeW γ ω) t (pauliZ x) = pauliZ x :=
  by exact SpinCorrelations.Provider.free_conserved γ ω t x

end SpinCorrelations

end
