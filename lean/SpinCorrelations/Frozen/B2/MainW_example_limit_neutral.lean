module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.MainW_example_limit_neutral

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 1201-1216, second limit: `E max_ψ |Cov_ψ(A_n,B_n)| → 1` also in the sector of zero magnetization, as
`n → ∞` through the even integers, for every fixed `λ ∈ [0,1]`, `d ≥ 1` and `m ≥ 8` with `4m - 4 ≥ d`. -/
theorem mainW_example_limit_neutral {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {m d : ℕ} (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4)
    (ψ : ∀ n : ℕ, Disorder n → NeutralConfig n → Config n → ℂ)
    (hψ : ∀ n, Even n → ∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ n ω)) :
    (∀ n, Even n → AEMeasurable (fun ω => maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d))
      (disorderMeasure n)) ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
          (maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n)
        (atTop ⊓ 𝓟 {n | Even n}) (𝓝 1) :=
  by exact SpinCorrelations.Provider.mainW_example_limit_neutral h0 h1 hγ hγ8 hd hm hmd ψ hψ

end SpinCorrelations

end
