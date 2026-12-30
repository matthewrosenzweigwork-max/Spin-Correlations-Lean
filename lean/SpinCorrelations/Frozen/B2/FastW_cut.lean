module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.FastW_cut

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The bound (5.2) for the fast family: `‖τ_t(M_b) - M_b‖ ≤ 2` for every realization and every real `t` (lines
1684-1691, 1838-1839). -/
theorem fastW_cut {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ)
    {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    ‖heisenberg (hamiltonian (fastW lam) γ ω) t (leftZ n b) - leftZ n b‖ ≤ 2 :=
  by exact SpinCorrelations.Provider.fastW_cut h0 h1 γ ω t hb hbn

end SpinCorrelations

end
