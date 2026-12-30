module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C2.FormProduct_two_sublevel

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- For `m = 2` the volume estimate of line 852 fails, "as is also seen from `F(v) = |v_1² - v_2²|`"
(lines 918-919): `{F < b}` has infinite area for every `b > 0`, and inside the square `[-1,1]²` its area is
not `O(b)` as `b ↓ 0`. -/
theorem formProduct_two_sublevel :
    (∀ b : ℝ, 0 < b → volume {v : Fin 2 → ℝ | formProduct v < b} = ⊤) ∧
      Tendsto (fun b : ℝ => volume {v : Fin 2 → ℝ | ‖v‖ ≤ 1 ∧ formProduct v < b} / ENNReal.ofReal b)
        (𝓝[>] 0) (𝓝 ⊤) :=
  by exact SpinCorrelations.Provider.formProduct_two_sublevel

end SpinCorrelations

end
