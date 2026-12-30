module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Families

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_family`. -/
theorem Provider.fastW_family :
    (∀ (lam : ℝ) (ℓ : ℕ),
      fastW lam ℓ = ((1 - lam : ℝ) : ℂ) • fastW 0 ℓ + (lam : ℂ) • fastW 1 ℓ) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, IsRealSymm (fastW lam ℓ) ∧ ‖fastW lam ℓ‖ ≤ 1 ∧
      PreservesMagnetization (fastW lam ℓ)) ∧
    (∀ lam : ℝ, fastW lam 1 = pauliZ 0 ∧ fastW lam 2 = pauliZ 0 * pauliZ 1) ∧
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ N : ℕ, ∃ ℓ : ℕ, N ≤ ℓ ∧ fastW lam ℓ ≠ 0 := by
  refine ⟨fastW_affine, fun lam h0 h1 ℓ => ?_, fun _ => ⟨rfl, rfl⟩, fun lam _ _ N => ?_⟩
  · rw [fastW_eq]
    have h := (fastFamily lam).toW_symmetry ℓ
    exact ⟨h.1, (fastFamily lam).norm_toW_le (fastFamily_bridgeLeOne h0 h1) ℓ, h.2.1⟩
  · refine ⟨4 * (N + 12) ^ 2 + 10, by nlinarith, (fastW_ne_zero lam (by omega)).1⟩

end SpinCorrelations

end

