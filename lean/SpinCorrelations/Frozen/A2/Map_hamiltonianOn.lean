module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Map_hamiltonianOn

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The restriction of `H_n` to a subinterval `J` has the law of `H_{|J|}` (lines 152-155). -/
theorem map_hamiltonianOn (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) :
    (disorderMeasure n).map (hamiltonianOn W γ J) =
      (disorderMeasure J.len).map (hamiltonian W γ) :=
  by exact SpinCorrelations.Provider.map_hamiltonianOn W γ J

end SpinCorrelations

end
