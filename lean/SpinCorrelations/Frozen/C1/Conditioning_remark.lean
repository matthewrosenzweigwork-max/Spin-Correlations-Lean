module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.Conditioning_remark

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Remark 4.1, lines 1651-1672. There is `b₀ > 0`, depending on `γ` only, with
`P(E_n^-) ≤ (qT/(2m))^m ≤ e^{-b₀(log n)²}` for large `n`. If `0 < c|log γ|a^α < b₀` and `L = ⌊a(log n)^{2/α}⌋`,
then for large `n`: `k < L < r`, `E_n ⊆ E_n^-`, the single event `B_[1,L] = E_n^-` satisfies (1.8),
`E|𝓡_n| = L P(E_n^-)`, `P(E_n) > 0` and `E[|D_n ∩ 𝓡_n| | E_n] = L - k`. Moreover `E|𝓡_n| → 0`, while `L - k` is of
order `(log n)^{2/α}`. The optimality question at 1673-1675 is not a claim. -/
theorem conditioning_remark {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ b₀ : ℝ, 0 < b₀ ∧
      (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (disorderMeasure n).real (leftWordEvent γ n) ≤
            (2 * fieldWindow γ (Nat.log 2 (obstructionDist n))) ^ Nat.log 2 (obstructionDist n) ∧
          (2 * fieldWindow γ (Nat.log 2 (obstructionDist n))) ^ Nat.log 2 (obstructionDist n) ≤
            Real.exp (-(b₀ * Real.log n ^ 2))) ∧
      ∀ c α a : ℝ, 0 < c → 0 < α → α < 1 → 0 < a → c * |Real.log γ| * a ^ α < b₀ →
        (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          let L := ⌊a * Real.log n ^ (2 / α)⌋₊
          let B : Interval n → Set (Disorder n) := singleEvent L (leftWordEvent γ n)
          obstructionWordLen n < L ∧ L < obstructionDist n ∧
            resonanceEvent γ n ⊆ leftWordEvent γ n ∧ CoverCondition γ α c B ∧
            ∫ ω, ((coveredSites B ω).card : ℝ) ∂disorderMeasure n =
              L * (disorderMeasure n).real (leftWordEvent γ n) ∧
            0 < (disorderMeasure n).real (resonanceEvent γ n) ∧
            ∫ ω, ((middleSites n 0 ∩ coveredSites B ω).card : ℝ)
                ∂ProbabilityTheory.cond (disorderMeasure n) (resonanceEvent γ n) =
              (L : ℝ) - obstructionWordLen n) ∧
        Tendsto (fun n : ℕ => (⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) *
          (disorderMeasure n).real (leftWordEvent γ n)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => ((⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) - obstructionWordLen n) /
          Real.log n ^ (2 / α)) atTop (𝓝 a) :=
  by exact SpinCorrelations.Provider.conditioning_remark hγ hγ8

end SpinCorrelations

end
