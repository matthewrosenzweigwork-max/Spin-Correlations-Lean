module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.MainW_no_distance_bound

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The sum in (3.26) cannot be replaced by a function of the distance that tends to zero
(lines 1197-1199). For fixed `λ ∈ [0,1]` and `γ`, there is no `f`, independent of `n`, of the two supports
and of the observables, with `f(δ) → 0` and `E max_ψ |Cov_ψ(A,B)| ≤ f(dist(S,T))` for all `n ≥ 1`, all
disjoint nonempty `S`, `T` and all contractions `A`, `B` supported there. The paper says this at
`λ = 0`. -/
theorem mainW_no_distance_bound {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty → Disjoint S T →
        ∀ A B : Op n, SupportedIn S A → SupportedIn T B → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
          ∀ ψ : Disorder n → Config n → Config n → ℂ,
            (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
              ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
                ENNReal.ofReal (f (siteDist S T)) :=
  by exact SpinCorrelations.Provider.mainW_no_distance_bound h0 h1 hγ hγ8

end SpinCorrelations

end
