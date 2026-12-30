module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.IdentDistrib_spectrum

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The law of the spectrum of the restriction depends only on the length of the subinterval
(lines 153-155). The spectrum with multiplicities is given by the characteristic polynomial. -/
theorem identDistrib_spectrum (W : Interaction) (γ : ℝ) {n n' : ℕ} (J : Interval n)
    (J' : Interval n') (h : J.len = J'.len) :
    ProbabilityTheory.IdentDistrib
      (fun ω (i : ℕ) => (hamiltonianOn W γ J ω).charpoly.coeff i)
      (fun ω (i : ℕ) => (hamiltonianOn W γ J' ω).charpoly.coeff i)
      (disorderMeasure n) (disorderMeasure n') :=
  by exact SpinCorrelations.Provider.identDistrib_spectrum W γ J J' h

end SpinCorrelations

end
