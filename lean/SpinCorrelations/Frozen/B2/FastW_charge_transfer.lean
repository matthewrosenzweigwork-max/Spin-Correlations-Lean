module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.FastW_charge_transfer

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- For the fast family too, the maximal net charge transfer across any cut is at most one, for every realization (lines
1727-1730, 1838-1839). -/
theorem fastW_charge_transfer {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    maxChargeTransfer (hamiltonian (fastW lam) γ ω) b ≤ 1 ∧
      ∀ t : ℝ, ‖heisenberg (hamiltonian (fastW lam) γ ω) t (rightCharge n b) - rightCharge n b‖ ≤ 1 :=
  by exact SpinCorrelations.Provider.fastW_charge_transfer h0 h1 γ ω hb hbn

end SpinCorrelations

end
