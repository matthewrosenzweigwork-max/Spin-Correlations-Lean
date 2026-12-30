module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Families

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_family`. -/
theorem Provider.mainW_family :
    (∀ (lam : ℝ) (ℓ : ℕ),
      mainW lam ℓ = ((1 - lam : ℝ) : ℂ) • mainW 0 ℓ + (lam : ℂ) • mainW 1 ℓ) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ,
      IsRealSymm (mainW lam ℓ) ∧ ‖mainW lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (mainW lam ℓ)) ∧
    ∀ lam : ℝ, mainW lam 1 = pauliZ 0 ∧ mainW lam 2 = pauliZ 0 * pauliZ 1 := by
  refine ⟨mainW_affine, fun lam h0 h1 ℓ => ?_, fun _ => ⟨rfl, rfl⟩⟩
  rw [mainW_eq]
  have h := (mainFamily lam).toW_symmetry ℓ
  exact ⟨h.1, (mainFamily lam).norm_toW_le (mainFamily_bridgeLeOne h0 h1) ℓ, h.2.1⟩

end SpinCorrelations

end

