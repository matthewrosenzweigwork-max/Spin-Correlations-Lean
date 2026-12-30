module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Memory

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_memory_persists`. -/
theorem Provider.fastW_memory_persists : ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    ∀ (γ : ℝ) (n : ℕ) (ω : Disorder n) (t : ℝ) (x : Fin n),
      c ≤ ((2 : ℝ) ^ n)⁻¹ *
        (trace (heisenberg (hamiltonian (fastW lam) γ ω) t (pauliZ x) * pauliZ x)).re := by
  refine ⟨_, ?_, fun lam _ _ γ n ω t x => by
    rw [fastW_eq]; exact (memory_family (fastFamily lam) γ ω t x).2⟩
  have h := hasSum_memory
  rw [h.1.tsum_eq]
  linarith [h.2]

end SpinCorrelations

end

