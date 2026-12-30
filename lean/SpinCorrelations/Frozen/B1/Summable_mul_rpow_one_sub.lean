module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Provider.B1.Summable_mul_rpow_one_sub

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The series `∑_{j ≥ 1} j γ^{(1-c)j}` of line 1053 converges for every `c < 1`, so the infinite sums in
`mainW_quasilocal_diagonalization_sharp` and `fastW_quasilocal_diagonalization_sharp` are genuine sums; the term
`j = 0` is zero. -/
theorem summable_mul_rpow_one_sub {γ c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : c < 1) :
    Summable (fun j : ℕ => (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) :=
  by exact SpinCorrelations.Provider.summable_mul_rpow_one_sub hγ hγ1 hc

end SpinCorrelations

end
