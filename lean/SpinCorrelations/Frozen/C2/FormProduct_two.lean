module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C2.FormProduct_two

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- For `m = 2`, `F(v) = |v_1² - v_2²|` (line 919). -/
theorem formProduct_two (v : Fin 2 → ℝ) : formProduct v = |v 0 ^ 2 - v 1 ^ 2| :=
  by exact SpinCorrelations.Provider.formProduct_two v

end SpinCorrelations

end
