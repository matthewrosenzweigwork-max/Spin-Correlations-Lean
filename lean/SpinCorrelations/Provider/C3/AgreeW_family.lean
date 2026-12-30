module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Families

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.agreeW_family`. -/
theorem Provider.agreeW_family (R : ℕ) :
    (∀ (lam : ℝ) (ℓ : ℕ),
      agreeW R lam ℓ = ((1 - lam : ℝ) : ℂ) • agreeW R 0 ℓ + (lam : ℂ) • agreeW R 1 ℓ) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, IsRealSymm (agreeW R lam ℓ) ∧
      ‖agreeW R lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (agreeW R lam ℓ)) ∧
    (∀ lam : ℝ, agreeW R lam 1 = pauliZ 0 ∧ agreeW R lam 2 = pauliZ 0 * pauliZ 1) ∧
    ∀ ℓ : ℕ, agreeW R 0 ℓ = mainW 0 ℓ := by
  refine ⟨agreeW_affine R, fun lam h0 h1 ℓ => ?_, fun _ => ⟨rfl, rfl⟩, agreeW_zero R⟩
  rw [agreeW_eq]
  have h := (agreeFamily R lam).toW_symmetry ℓ
  exact ⟨h.1, (agreeFamily R lam).norm_toW_le (agreeFamily_bridgeLeOne R h0 h1) ℓ, h.2.1⟩

end SpinCorrelations

end

