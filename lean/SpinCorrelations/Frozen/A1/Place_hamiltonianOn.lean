module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Place_hamiltonianOn

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The restriction to `J`, put back on the chain, is the sum of the terms of (1.1) inside `J`
(lines 152-155). -/
theorem place_hamiltonianOn (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) (ω : Disorder n) :
    J.place (hamiltonianOn W γ J ω) =
      ∑ x ∈ J.sites, (field ω x : ℂ) • pauliZ x +
        ∑ I : Interval n with I.sites ⊆ J.sites,
          ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len) :=
  by exact SpinCorrelations.Provider.place_hamiltonianOn W γ J ω

end SpinCorrelations

end
