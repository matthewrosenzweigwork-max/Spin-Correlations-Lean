module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.SmallPerturbation

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.deltaPhi_bound`. -/
theorem Provider.deltaPhi_bound {lam γ b : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hb : 0 < b) (hbγ : b < |Real.log γ|) :
    Summable (fun ℓ : {ℓ : ℕ // 298 ≤ ℓ} => (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ)) ∧
      ∀ (n : ℕ) (ω : Disorder n) (x : Fin n),
        ∑ I : Interval n with x ∈ I.sites, Real.exp (b * I.len) * ‖deltaPhi lam γ ω I‖ ≤
          lam * ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ) := by
  refine deltaPhi_bound_aux h0 hγ ?_
  have h2 : Real.log γ < 0 := Real.log_neg hγ (by linarith)
  rw [abs_of_neg h2] at hbγ
  calc Real.exp b * γ < Real.exp (-Real.log γ) * γ := by gcongr
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hγ, inv_mul_cancel₀ hγ.ne']

end SpinCorrelations

end

