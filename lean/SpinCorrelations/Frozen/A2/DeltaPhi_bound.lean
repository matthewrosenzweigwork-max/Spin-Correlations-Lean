module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.DeltaPhi_bound

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- (1.7), lines 277-284: for `0 < b < |log γ|`,
`sup_x ∑_{I ∋ x} e^{b|I|} ‖ΔΦ_I‖ ≤ λ ∑_{ℓ ≥ 298} ℓ (e^b γ)^ℓ`, and the series converges. -/
theorem deltaPhi_bound {lam γ b : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hb : 0 < b) (hbγ : b < |Real.log γ|) :
    Summable (fun ℓ : {ℓ : ℕ // 298 ≤ ℓ} => (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ)) ∧
      ∀ (n : ℕ) (ω : Disorder n) (x : Fin n),
        ∑ I : Interval n with x ∈ I.sites, Real.exp (b * I.len) * ‖deltaPhi lam γ ω I‖ ≤
          lam * ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ) :=
  by exact SpinCorrelations.Provider.deltaPhi_bound h0 h1 hγ hγ8 hb hbγ

end SpinCorrelations

end
