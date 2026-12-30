module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.SmallPerturbation

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.free_conserved`. -/
theorem Provider.free_conserved (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ) (x : Fin n) :
    heisenberg (hamiltonian freeW γ ω) t (pauliZ x) = pauliZ x := by
  exact heisenberg_of_commute (commute_pauliZ_free γ ω x) t

end SpinCorrelations

end

