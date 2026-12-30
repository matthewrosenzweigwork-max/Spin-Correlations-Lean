module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.PlaneCase

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.formProduct_two_sublevel`. -/
theorem Provider.formProduct_two_sublevel :
    (∀ b : ℝ, 0 < b → volume {v : Fin 2 → ℝ | formProduct v < b} = ⊤) ∧
      Tendsto (fun b : ℝ => volume {v : Fin 2 → ℝ | ‖v‖ ≤ 1 ∧ formProduct v < b} / ENNReal.ofReal b)
        (𝓝[>] 0) (𝓝 ⊤) := by
  exact formProduct_two_sublevel_aux

end SpinCorrelations

end

