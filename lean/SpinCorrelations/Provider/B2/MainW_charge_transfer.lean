module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Cut

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.mainW_charge_transfer`. -/
theorem Provider.mainW_charge_transfer {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    maxChargeTransfer (hamiltonian (mainW lam) γ ω) b ≤ 1 ∧
      ∀ t : ℝ, ‖heisenberg (hamiltonian (mainW lam) γ ω) t (rightCharge n b) - rightCharge n b‖ ≤ 1 := by
  rw [mainW_eq]
  exact (charge_of_cut ((mainFamily lam).hamiltonian_preservesMagnetization γ ω) fun t => by
    obtain ⟨-, -, -, h⟩ := cut_family (mainFamily lam) γ ω t hbn.le
    exact h).2

end SpinCorrelations

end

