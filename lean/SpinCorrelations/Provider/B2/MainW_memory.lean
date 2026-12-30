module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Memory

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.mainW_memory`. -/
theorem Provider.mainW_memory {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ)
    (x : Fin n) :
    Summable (fun m : {m : ℕ // 8 ≤ m} =>
        (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ))) ∧
      (trace (heisenberg (hamiltonian (mainW lam) γ ω) t (pauliZ x) * pauliZ x)).im = 0 ∧
      1 - 2 * ∑' m : {m : ℕ // 8 ≤ m},
          (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) ≤
        ((2 : ℝ) ^ n)⁻¹ *
          (trace (heisenberg (hamiltonian (mainW lam) γ ω) t (pauliZ x) * pauliZ x)).re := by
  rw [mainW_eq]
  exact ⟨hasSum_memory.1.summable, memory_family (mainFamily lam) γ ω t x⟩

end SpinCorrelations

end

