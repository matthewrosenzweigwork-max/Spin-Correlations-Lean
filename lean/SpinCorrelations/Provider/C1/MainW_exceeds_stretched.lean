module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Lib.Prob.ExceedsStretched

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.mainW_exceeds_stretched`. -/
theorem Provider.mainW_exceeds_stretched {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 256 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9),
        ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
            (opJAt n y (by have := eight_le_log (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := eight_le_log (hr₀.trans hr'); omega))) ∂disorderMeasure n := by
  intro C' c' α hC hc hα
  obtain ⟨r₀, hr₀, H⟩ := allWords_exceeds (fun _ => lam) (R := 0) (fun ℓ => ((mainFamily lam).toW_symmetry ℓ).1.isHermitian)
    (fun _ _ => rfl) h0 h1 hγ hγ8 hC hc hα
  refine ⟨r₀, hr₀, fun r hr' n y hy hfit ψ hψ => (H r hr' n y hy hfit _ _).1 ψ fun ω => ?_⟩
  have := hψ ω
  rwa [mainW_eq] at this

end SpinCorrelations

end

