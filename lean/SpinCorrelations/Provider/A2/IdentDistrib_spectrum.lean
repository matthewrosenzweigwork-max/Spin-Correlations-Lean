module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Restriction

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.identDistrib_spectrum`. -/
theorem Provider.identDistrib_spectrum (W : Interaction) (γ : ℝ) {n n' : ℕ} (J : Interval n)
    (J' : Interval n') (h : J.len = J'.len) :
    ProbabilityTheory.IdentDistrib
      (fun ω (i : ℕ) => (hamiltonianOn W γ J ω).charpoly.coeff i)
      (fun ω (i : ℕ) => (hamiltonianOn W γ J' ω).charpoly.coeff i)
      (disorderMeasure n) (disorderMeasure n') := by
  exact identDistrib_spectrum_aux W γ J J' h

end SpinCorrelations

end

