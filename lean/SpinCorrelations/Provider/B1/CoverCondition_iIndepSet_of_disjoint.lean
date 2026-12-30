module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.IIndepFun_disorder

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- Proof of `SpinCorrelations.CoverCondition.iIndepSet_of_disjoint`. -/
theorem Provider.CoverCondition.iIndepSet_of_disjoint {γ α c : ℝ} {n : ℕ} {B : Interval n → Set (Disorder n)}
    (hB : CoverCondition γ α c B) {ι : Type*} (I : ι → Interval n)
    (hI : Pairwise fun i j => Disjoint (I i).sites (I j).sites) :
    ProbabilityTheory.iIndepSet (fun i => B (I i)) (disorderMeasure n) := by
  classical
  let F : Fin n ⊕ Interval n → MeasurableSpace (Disorder n) := fun i =>
    MeasurableSpace.comap (fun ω : Disorder n => (ω i : ℝ)) inferInstance
  let T : Finset (Fin n) → Set (Fin n ⊕ Interval n) := fun S =>
    {i | Sum.elim (fun x => x ∈ S) (fun J : Interval n => J.sites ⊆ S) i}
  have hF : ProbabilityTheory.iIndep F (disorderMeasure n) :=
    (ProbabilityTheory.iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_disorder n)
  have hF_le : ∀ i, F i ≤ MeasurableSpace.pi := fun i =>
    (measurable_subtypeVal.comp (measurable_pi_apply i)).comap_le
  have hσ : ∀ S, disorderSigma S ≤ ⨆ i ∈ T S, F i := fun S =>
    sup_le (iSup₂_le fun x hx => le_iSup₂_of_le (f := fun i (_ : i ∈ T S) => F i) (Sum.inl x) hx le_rfl)
      (iSup₂_le fun J hJ => le_iSup₂_of_le (f := fun i (_ : i ∈ T S) => F i) (Sum.inr J) hJ le_rfl)
  have hBT : ∀ i, MeasurableSet[⨆ k ∈ T (I i).sites, F k] (B (I i)) := fun i =>
    hσ _ _ (hB.measurableSet (I i))
  have hdisj : ∀ i j, i ≠ j → Disjoint (T (I i).sites) (T (I j).sites) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro (x | J) h1 h2
    · exact Finset.disjoint_left.1 (hI hij) h1 h2
    · have hJ : J.first ∈ J.sites := Finset.mem_Icc.2 ⟨le_rfl, J.le⟩
      exact Finset.disjoint_left.1 (hI hij) (h1 hJ) (h2 hJ)
  refine (ProbabilityTheory.iIndepSet_iff_meas_biInter fun i =>
    (iSup₂_le fun k _ => hF_le k : ⨆ k ∈ T (I i).sites, F k ≤ _) _ (hBT i)).2 fun s => ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih]
    have hd : Disjoint (T (I a).sites) (⋃ j ∈ s, T (I j).sites) :=
      Set.disjoint_iUnion₂_right.2 fun j hj => hdisj a j fun h => ha (h ▸ hj)
    refine (ProbabilityTheory.Indep_iff _ _ _).1
      (ProbabilityTheory.indep_iSup_of_disjoint hF_le hF hd) _ _ (hBT a) ?_
    refine Finset.measurableSet_biInter s fun j hj => ?_
    exact (iSup₂_le fun k hk => le_iSup₂_of_le (f := fun i (_ : i ∈ ⋃ j ∈ s, T (I j).sites) => F i) k
      (Set.mem_iUnion₂.2 ⟨j, hj, hk⟩) le_rfl :
        ⨆ k ∈ T (I j).sites, F k ≤ ⨆ k ∈ ⋃ j ∈ s, T (I j).sites, F k) _ (hBT j)

end SpinCorrelations

end
