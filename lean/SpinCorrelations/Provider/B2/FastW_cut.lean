module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Cut

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_cut`. -/
theorem Provider.fastW_cut {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ)
    {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    ‖heisenberg (hamiltonian (fastW lam) γ ω) t (leftZ n b) - leftZ n b‖ ≤ 2 := by
  rw [fastW_eq]
  obtain ⟨-, -, -, h⟩ := cut_family (fastFamily lam) γ ω t hbn.le
  exact h

end SpinCorrelations

end

