module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.CoverCondition_iIndepSet_of_disjoint

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- DHH Theorem 1 (i), last sentence: the events associated with disjoint intervals are independent. Stated as
mutual independence of `B_{I_i}` for any family of pairwise disjoint intervals; two intervals are the special
case of a two-element index type. A consequence of the cover condition (lines 350-356): only its clause that
`B_I` is an event of the disorder in `I` is used. -/
theorem CoverCondition.iIndepSet_of_disjoint {γ α c : ℝ} {n : ℕ} {B : Interval n → Set (Disorder n)}
    (hB : CoverCondition γ α c B) {ι : Type*} (I : ι → Interval n)
    (hI : Pairwise fun i j => Disjoint (I i).sites (I j).sites) :
    ProbabilityTheory.iIndepSet (fun i => B (I i)) (disorderMeasure n) :=
  by exact SpinCorrelations.Provider.CoverCondition.iIndepSet_of_disjoint hB I hI

end SpinCorrelations

end
