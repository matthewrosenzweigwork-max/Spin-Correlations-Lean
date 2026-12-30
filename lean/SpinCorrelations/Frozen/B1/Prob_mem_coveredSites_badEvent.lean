module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.Prob_mem_coveredSites_badEvent

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- Lines 954-958 ("In fact, summing only over word intervals"): for `0 < γ ≤ 1/8`, every `n` and every site
`x`, `P(x ∈ 𝓡) ≤ ∑_{m≥8} k_m γ^{k_m/3} ≤ ∑_{m≥8} (4m+10) 2^{-4m-10} < 1.1·10⁻¹¹`, with the `𝓡` of (3.1)
and `k_m = 4m+10`. Both series converge, so the `tsum`s are genuine sums. The supremum over `x` is stated as a
bound for every `x`; the middle terms do not depend on `n` or `x`. -/
theorem prob_mem_coveredSites_badEvent {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    Summable (fun m : {m : ℕ // 8 ≤ m} => (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      Summable (fun m : {m : ℕ // 8 ≤ m} =>
        (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10)) ∧
      (∀ (n : ℕ) (x : Fin n),
        (disorderMeasure n).real {ω | x ∈ coveredSites (badEvent γ) ω} ≤
          ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤
        ∑' m : {m : ℕ // 8 ≤ m}, (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) ∧
      ∑' m : {m : ℕ // 8 ≤ m}, (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) <
        1.1 * (10 : ℝ) ^ (-11 : ℤ) :=
  by exact SpinCorrelations.Provider.prob_mem_coveredSites_badEvent hγ hγ8

end SpinCorrelations

end
