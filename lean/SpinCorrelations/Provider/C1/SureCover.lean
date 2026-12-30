module

public import SpinCorrelations.Lib.Rot.SureCover
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.sureCover`. -/
theorem Provider.sureCover {γ c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hu : (√2)⁻¹ ≤ γ ^ c) {n : ℕ}
    (hn : 2 ≤ n) :
    (∀ α : ℝ, 0 < α → α < 1 → CoverCondition γ α c (sureCoverEvent (n := n) (γ ^ c))) ∧
      ∀ ω : Disorder n, coveredSites (sureCoverEvent (γ ^ c)) ω = Finset.univ := by
  exact ⟨fun _ _ hα1 => coverCondition_sureCoverEvent hγ hγ1 hc hu hα1, fun ω => coveredSites_sureCoverEvent _ hn ω⟩

end SpinCorrelations

end
