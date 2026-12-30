module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.MainW_cut

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- (5.2), lines 1684-1691: for every realization, every real `t` and `1 ≤ b < n`,
`‖τ_t(M_b) - M_b‖ ≤ 2`. No bound on `γ` is needed. -/
theorem mainW_cut {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ)
    {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    ‖heisenberg (hamiltonian (mainW lam) γ ω) t (leftZ n b) - leftZ n b‖ ≤ 2 :=
  by exact SpinCorrelations.Provider.mainW_cut h0 h1 γ ω t hb hbn

end SpinCorrelations

end
