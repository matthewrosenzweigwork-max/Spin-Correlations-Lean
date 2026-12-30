module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Cut

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_charge_transfer`. -/
theorem Provider.fastW_charge_transfer {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    maxChargeTransfer (hamiltonian (fastW lam) γ ω) b ≤ 1 ∧
      ∀ t : ℝ, ‖heisenberg (hamiltonian (fastW lam) γ ω) t (rightCharge n b) - rightCharge n b‖ ≤ 1 := by
  rw [fastW_eq]
  exact (charge_of_cut ((fastFamily lam).hamiltonian_preservesMagnetization γ ω) fun t => by
    obtain ⟨-, -, -, h⟩ := cut_family (fastFamily lam) γ ω t hbn.le
    exact h).2

end SpinCorrelations

end

