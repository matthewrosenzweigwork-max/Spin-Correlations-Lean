module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Superposition_cov

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- If `σ`, `τ` differ at `x ≠ y`, then in either superposition `Z_x` and `Z_y` have mean zero, that is, the
values `±1` are equally likely, `Z_x Z_y` is constant, and the absolute covariance is one
(lines 104-110). -/
theorem superposition_cov {n : ℕ} (σ τ : Config n) (x y : Fin n) (hxy : x ≠ y) (hx : σ x ≠ τ x)
    (hy : σ y ≠ τ y) (plus : Bool) :
    braket (superposition σ τ plus) (superposition σ τ plus) = 1 ∧
      braket (superposition σ τ plus) (pauliZ x *ᵥ superposition σ τ plus) = 0 ∧
      braket (superposition σ τ plus) (pauliZ y *ᵥ superposition σ τ plus) = 0 ∧
      (pauliZ x * pauliZ y) *ᵥ superposition σ τ plus =
        ((spin (σ x) * spin (σ y) : ℤ) : ℂ) • superposition σ τ plus ∧
      ‖cov (superposition σ τ plus) (pauliZ x) (pauliZ y)‖ = 1 :=
  by exact SpinCorrelations.Provider.superposition_cov σ τ x y hxy hx hy plus

end SpinCorrelations

end
