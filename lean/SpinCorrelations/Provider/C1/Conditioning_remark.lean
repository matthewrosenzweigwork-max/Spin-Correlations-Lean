module

public import SpinCorrelations.Lib.Rot.Conditioning
public import SpinCorrelations.Lib.Rot.Consequences
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.conditioning_remark`. -/
theorem Provider.conditioning_remark {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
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
          Real.log n ^ (2 / α)) atTop (𝓝 a) := by
  exact ⟨|Real.log γ|, abs_log_pos hγ (by linarith), by
    obtain ⟨_, n₁, hn₁⟩ := exists_obstruction_threshold one_pos
    exact ⟨max n₁ 129, fun n hn => ⟨prob_leftWordEvent_le hγ hγ8 (hn₁ n (le_of_max_le_left hn)).1,
      two_mul_fieldWindow_pow_le hγ hγ8 (le_of_max_le_right hn) (hn₁ n (le_of_max_le_left hn)).1⟩⟩,
    fun c α a hc hα0 hα1 ha hab =>
      ⟨conditioning_eventually hγ hγ8 hc hα0 hα1 ha hab, conditioning_limits hγ hγ8 hα0 hα1 ha⟩⟩

end SpinCorrelations

end
