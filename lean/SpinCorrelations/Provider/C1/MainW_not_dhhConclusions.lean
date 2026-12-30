module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.C1.MainW_not_dhh

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.mainW_not_dhhConclusions`. -/
theorem Provider.mainW_not_dhhConclusions {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ¬ ∃ c α C γ₀ : ℝ, 0 < c ∧ 0 < α ∧ α < 1 ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ < γ₀ → DHHConclusions (mainW lam) γ α c C :=
  fun ⟨c, α, C, γ₀, hc, h2, h3, h4, h⟩ => mainW_not_dhh h0 h1 ⟨c, α, C, γ₀, hc, h2, h3, h4,
    fun n hn γ h5 h6 => let ⟨B, U, hBU⟩ := h γ h5 h6 n hn
      ⟨B, U, hBU.diagonalizes, hBU.cover, hBU.locality⟩⟩

end SpinCorrelations

end
