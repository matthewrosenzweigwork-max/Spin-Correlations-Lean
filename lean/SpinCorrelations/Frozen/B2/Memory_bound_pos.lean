module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.Memory_bound_pos

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The right-hand side of (5.1) is positive; its value is `1 - 5.7·10⁻⁹` up to rounding. It depends on neither
`n`, `t`, `x`, `γ`, `λ` nor the disorder. This is what "persists" (lines 81, 196, 314-315) needs beyond
(5.1). -/
theorem memory_bound_pos :
    0 < 1 - 2 * ∑' m : {m : ℕ // 8 ≤ m},
      (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) :=
  by exact SpinCorrelations.Provider.memory_bound_pos

end SpinCorrelations

end
