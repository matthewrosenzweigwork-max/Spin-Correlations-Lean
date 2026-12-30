module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C3.AgreeW_place_eq

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 1746-1750: for the variant with parameter `R`, the interactions at any two values of `λ`, in
particular at `λ = 0` and at `λ > 0`, coincide on every interval of length at most `R`, in every chain. -/
theorem agreeW_place_eq (R : ℕ) {n : ℕ} (I : Interval n) (hI : I.len ≤ R) (lam lam' : ℝ) :
    I.place (agreeW R lam I.len) = I.place (agreeW R lam' I.len) :=
  by exact SpinCorrelations.Provider.agreeW_place_eq R I hI lam lam'

end SpinCorrelations

end
