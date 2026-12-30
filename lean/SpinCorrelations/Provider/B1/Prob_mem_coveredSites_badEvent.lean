module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.BadSeries

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- Proof of `SpinCorrelations.prob_mem_coveredSites_badEvent`. -/
theorem Provider.prob_mem_coveredSites_badEvent {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    Summable (fun m : {m : ℕ // 8 ≤ m} => (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      Summable (fun m : {m : ℕ // 8 ≤ m} =>
        (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10)) ∧
      (∀ (n : ℕ) (x : Fin n),
        (disorderMeasure n).real {ω | x ∈ coveredSites (badEvent γ) ω} ≤
          ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤
        ∑' m : {m : ℕ // 8 ≤ m}, (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) ∧
      ∑' m : {m : ℕ // 8 ≤ m}, (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) <
        1.1 * (10 : ℝ) ^ (-11 : ℤ) := by
  exact prob_mem_coveredSites_badEvent_aux hγ hγ8

end SpinCorrelations

end

