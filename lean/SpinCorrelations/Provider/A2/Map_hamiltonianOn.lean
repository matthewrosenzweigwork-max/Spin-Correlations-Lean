module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Restriction

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.map_hamiltonianOn`. -/
theorem Provider.map_hamiltonianOn (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) :
    (disorderMeasure n).map (hamiltonianOn W γ J) =
      (disorderMeasure J.len).map (hamiltonian W γ) := by
  exact map_hamiltonianOn_aux W γ J

end SpinCorrelations

end

