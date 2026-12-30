module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Restriction

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.place_hamiltonianOn`. -/
theorem Provider.place_hamiltonianOn (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) (ω : Disorder n) :
    J.place (hamiltonianOn W γ J ω) =
      ∑ x ∈ J.sites, (field ω x : ℂ) • pauliZ x +
        ∑ I : Interval n with I.sites ⊆ J.sites,
          ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len) := by
  exact place_hamiltonianOn_aux W γ J ω

end SpinCorrelations

end

