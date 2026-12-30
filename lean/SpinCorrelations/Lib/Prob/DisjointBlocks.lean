module

public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Rot.Count
public import TauCeti.Probability.Independence.DisjointBlocks

/-! # The disorder in disjoint sets of sites is independent -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory ProbabilityTheory

/-- The coordinates of the disorder that belong to a set `S` of sites: `h_x`, `x ∈ S`, and `ξ_J`, `J ⊆ S`. -/
def coordsIn {n : ℕ} (S : Finset (Fin n)) : Set (Fin n ⊕ Interval n) :=
  {i | Sum.elim (fun x => x ∈ S) (fun J : Interval n => J.sites ⊆ S) i}

theorem iIndepFun_coords (n : ℕ) :
    iIndepFun (fun (i : Fin n ⊕ Interval n) (ω : Disorder n) => ω i) (disorderMeasure n) :=
  iIndepFun_pi (X := fun _ (u : unitInterval) => u) fun _ => aemeasurable_id

theorem disorderSigma_le_blockSigma {n : ℕ} (S : Finset (Fin n)) :
    disorderSigma S ≤ TauCeti.Probability.blockSigma
      (fun (i : Fin n ⊕ Interval n) (ω : Disorder n) => ω i) (coordsIn S) := by
  refine sup_le (iSup₂_le fun x hx => ?_) (iSup₂_le fun J hJ => ?_)
  · exact Measurable.comap_le (measurable_subtypeVal.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun (i : Fin n ⊕ Interval n) (ω : Disorder n) => ω i) (show Sum.inl x ∈ coordsIn S from hx)))
  · exact Measurable.comap_le (measurable_subtypeVal.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun (i : Fin n ⊕ Interval n) (ω : Disorder n) => ω i) (show Sum.inr J ∈ coordsIn S from hJ)))

theorem disjoint_coordsIn {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    Disjoint (coordsIn S) (coordsIn T) := by
  rw [Set.disjoint_left]
  rintro (x | J) hS hT
  · exact Finset.disjoint_left.1 h hS hT
  · exact Finset.disjoint_left.1 h (hS J.first_mem_sites) (hT J.first_mem_sites)

/-- The σ-algebras of the disorder in pairwise disjoint sets of sites are independent. -/
theorem iIndep_disorderSigma {n : ℕ} {ι : Type*} {S : ι → Finset (Fin n)}
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    iIndep (fun i => disorderSigma (S i)) (disorderMeasure n) :=
  iIndep_of_iIndep_of_le ((iIndepFun_coords n).iIndep_blockSigma (fun _ i _ => measurable_pi_apply i)
    fun _ _ hij => disjoint_coordsIn (hS hij)) fun i => disorderSigma_le_blockSigma (S i)

/-- Lines 350-356: events of the disorder in disjoint intervals are independent. -/
theorem iIndepSet_of_disorderSigma {n : ℕ} {ι : Type*} {S : ι → Finset (Fin n)}
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) {E : ι → Set (Disorder n)}
    (hE : ∀ i, MeasurableSet[disorderSigma (S i)] (E i)) : iIndepSet E (disorderMeasure n) := by
  rw [iIndepSet_iff_iIndep]
  exact iIndep_of_iIndep_of_le (iIndep_disorderSigma hS) fun i =>
    MeasurableSpace.generateFrom_singleton_le (hE i)

end SpinCorrelations

end
