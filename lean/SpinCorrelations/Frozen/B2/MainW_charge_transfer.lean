module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.MainW_charge_transfer

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 1727-1730: the maximal net charge transfer across any cut is at most one, for every realization;
equivalently `‖N_R(t) - N_R(0)‖ ≤ 1` for all `t`. -/
theorem mainW_charge_transfer {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    maxChargeTransfer (hamiltonian (mainW lam) γ ω) b ≤ 1 ∧
      ∀ t : ℝ, ‖heisenberg (hamiltonian (mainW lam) γ ω) t (rightCharge n b) - rightCharge n b‖ ≤ 1 :=
  by exact SpinCorrelations.Provider.mainW_charge_transfer h0 h1 γ ω hb hbn

end SpinCorrelations

end
