module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.MemorySeries

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.memory_bound_pos`. -/
theorem Provider.memory_bound_pos :
    0 < 1 - 2 * ∑' m : {m : ℕ // 8 ≤ m},
      (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) := by
  have h := hasSum_memory
  rw [h.1.tsum_eq]
  linarith [h.2]

end SpinCorrelations

end

