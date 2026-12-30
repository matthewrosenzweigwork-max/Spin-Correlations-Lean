module

public import SpinCorrelations.Lib.Rot.System
public import SpinCorrelations.Definitions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Module.LinearMap.End

/-! Locality of the conjugations by `U = ∏_I U_I`: the expansion over sets of good intervals, for one realization. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The union of two intervals with a common site is an interval. -/
theorem Interval.exists_union {I J : Interval n} (h : ¬Disjoint I.sites J.sites) :
    ∃ K : Interval n, K.sites = I.sites ∪ J.sites := by
  rw [Interval.not_disjoint_iff] at h
  have hI : (I.first : ℕ) ≤ I.last := I.le
  have hJ : (J.first : ℕ) ≤ J.last := J.le
  refine ⟨⟨min I.first J.first, max I.last J.last,
    (min_le_left _ _).trans (I.le.trans (le_max_left _ _))⟩, ?_⟩
  ext x
  simp only [Finset.mem_union, Interval.mem_sites, Fin.val_min, Fin.val_max]
  omega

/-- A union of intervals meeting `S`, together with `S`, is an interval. -/
theorem Interval.exists_biUnion (S : Interval n) (s : Finset (Interval n))
    (h : ∀ I ∈ s, ¬Disjoint I.sites S.sites) :
    ∃ K : Interval n, K.sites = S.sites ∪ s.biUnion Interval.sites := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by simp⟩
  | insert I s _ ih =>
    obtain ⟨K, hK⟩ := ih fun J hJ => h J (Finset.mem_insert_of_mem hJ)
    have : ¬Disjoint I.sites K.sites := fun hd =>
      h I (Finset.mem_insert_self I s) (hd.mono_right (hK ▸ Finset.subset_union_left))
    obtain ⟨L, hL⟩ := Interval.exists_union this
    refine ⟨L, ?_⟩
    rw [hL, hK, Finset.biUnion_insert]
    ext x
    simp only [Finset.mem_union]
    tauto

theorem Interval.sites_injective : Function.Injective (Interval.sites (n := n)) := by
  intro I J h
  have h1 := Interval.sites_subset.1 h.le
  have h2 := Interval.sites_subset.1 h.ge
  exact Interval.ext (Fin.ext (by omega)) (Fin.ext (by omega))

namespace RotationSystem

variable (R : RotationSystem n)

/-- Conjugation by one rotation, `O ↦ U_I† O U_I`. -/
noncomputable def conjMap (I : Interval n) : Module.End ℂ (Op n) where
  toFun O := (R.U I)ᴴ * O * R.U I
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp

/-- `Δ_I`, line 1072. -/
noncomputable def delta (I : Interval n) : Module.End ℂ (Op n) := R.conjMap I - 1

theorem conjMap_apply (I : Interval n) (O : Op n) : R.conjMap I O = (R.U I)ᴴ * O * R.U I := rfl

theorem delta_apply (I : Interval n) (O : Op n) : R.delta I O = (R.U I)ᴴ * O * R.U I - O := rfl

theorem conjMap_commute (I J : Interval n) : Commute (R.conjMap I) (R.conjMap J) := by
  refine LinearMap.ext fun O => ?_
  have h := (R.commute I J).eq
  have h' : (R.U I)ᴴ * (R.U J)ᴴ = (R.U J)ᴴ * (R.U I)ᴴ := (R.adj.commute I J).eq
  simp only [mul_apply_eq_comp, conjMap_apply]
  calc _ = ((R.U I)ᴴ * (R.U J)ᴴ) * O * (R.U J * R.U I) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h', ← h]; simp only [Matrix.mul_assoc]

/-- Lines 1070-1076: the conjugation by the rotation on `I` is `Id + Δ_I`, and the `Δ_I` commute. -/
theorem delta_commute (I J : Interval n) :
    R.conjMap I = 1 + R.delta I ∧ Commute (R.delta I) (R.delta J) :=
  ⟨by simp [delta], ((R.conjMap_commute I J).sub_left (Commute.one_left _)).sub_right
    ((Commute.one_right _).sub_left (Commute.one_left _))⟩

/-- Lines 1077-1080: `‖Δ_I‖ ≤ 2 ‖U_I - 1‖`, hence `≤ 6 γ^{|I|/3}` where (3.8) holds. -/
theorem norm_delta_le (I : Interval n) (O : Op n) :
    ‖R.delta I O‖ ≤ 2 * ‖R.U I - 1‖ * ‖O‖ := by
  have hU : ‖R.U I‖ ≤ 1 := by
    have := CStarRing.norm_of_mem_unitary (E := Op n) (R.unitary I)
    exact this.le
  have e : R.delta I O = (R.U I - 1)ᴴ * O * R.U I + O * (R.U I - 1) := by
    rw [delta_apply, conjTranspose_sub, conjTranspose_one]; noncomm_ring
  have h1 : ‖(R.U I - 1)ᴴ * O * R.U I‖ ≤ ‖R.U I - 1‖ * ‖O‖ * 1 := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans_eq ?_) hU
      (norm_nonneg _) (by positivity))
    rw [l2_opNorm_conjTranspose]
  have h2 := norm_mul_le O (R.U I - 1)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  nlinarith

/-- The product of the `Δ_I`, `I ∈ 𝒜`. -/
noncomputable def deltaOn (s : Finset (Interval n)) : Module.End ℂ (Op n) :=
  s.noncommProd R.delta fun I _ J _ _ => (R.delta_commute I J).2

theorem deltaOn_empty : R.deltaOn ∅ = 1 := Finset.noncommProd_empty _ _

theorem deltaOn_insert {s : Finset (Interval n)} {I : Interval n} (h : I ∉ s) :
    R.deltaOn (insert I s) = R.delta I * R.deltaOn s := Finset.noncommProd_insert_of_notMem _ _ _ _ h

/-- The expansion of the product of the `Id + Δ_I` over subsets, line 1082. -/
theorem conj_prodOn_eq_sum (s : Finset (Interval n)) (O : Op n) :
    (R.prodOn s)ᴴ * O * R.prodOn s = ∑ A ∈ s.powerset, R.deltaOn A O := by
  induction s using Finset.induction_on with
  | empty => simp [prodOn_empty, deltaOn_empty]
  | insert I s hI ih =>
    have e : (R.prodOn (insert I s))ᴴ * O * R.prodOn (insert I s) =
        (1 + R.delta I) ((R.prodOn s)ᴴ * O * R.prodOn s) := by
      rw [← (R.delta_commute I I).1, conjMap_apply, prodOn_insert _ hI,
        (R.commute_U_prodOn I s).eq, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, ih, Finset.sum_powerset_insert hI, LinearMap.add_apply, one_apply_eq_self, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [R.deltaOn_insert fun h => hI (Finset.mem_powerset.1 hA h)]
    rfl

theorem deltaOn_supported {S : Finset (Fin n)} {O : Op n} (hO : SupportedIn S O)
    (s : Finset (Interval n)) : SupportedIn (S ∪ s.biUnion Interval.sites) (R.deltaOn s O) := by
  induction s using Finset.induction_on with
  | empty => simpa [deltaOn_empty] using hO
  | insert I s hI ih =>
    rw [R.deltaOn_insert hI, mul_apply_eq_comp, delta_apply]
    have h1 : SupportedIn (S ∪ (insert I s).biUnion Interval.sites) (R.U I) :=
      (R.supported I).mono ((Finset.subset_biUnion_of_mem Interval.sites
        (Finset.mem_insert_self I s)).trans Finset.subset_union_right)
    have h2 := ih.mono (Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left
      Interval.sites (Finset.subset_insert I s)))
    exact ((h1.conjTranspose.mul h2).mul h1).sub h2

theorem norm_deltaOn_le {b : Interval n → ℝ} {s : Finset (Interval n)}
    (hb : ∀ I ∈ s, 2 * ‖R.U I - 1‖ ≤ b I) (O : Op n) :
    ‖R.deltaOn s O‖ ≤ (∏ I ∈ s, b I) * ‖O‖ := by
  induction s using Finset.induction_on with
  | empty => simp [deltaOn_empty]
  | insert I s hI ih =>
    rw [R.deltaOn_insert hI, mul_apply_eq_comp, Finset.prod_insert hI, mul_assoc]
    refine (R.norm_delta_le I _).trans ?_
    have h1 := hb I (Finset.mem_insert_self I s)
    exact mul_le_mul h1 (ih fun J hJ => hb J (Finset.mem_insert_of_mem hJ)) (norm_nonneg _)
      (le_trans (by positivity) h1)

/-! ### The expansion for an observable supported in an interval `S` -/

/-- The intervals meeting `S` that lie in `S` or are bad, line 1062. -/
def innerSet (S : Interval n) (bad : Finset (Interval n)) : Finset (Interval n) :=
  Finset.univ.filter fun I => ¬Disjoint I.sites S.sites ∧ (I.sites ⊆ S.sites ∨ I ∈ bad)

/-- `𝒢`: the good intervals meeting `S` and extending outside it, line 1070. -/
def outerSet (S : Interval n) (bad : Finset (Interval n)) : Finset (Interval n) :=
  Finset.univ.filter fun I => ¬Disjoint I.sites S.sites ∧ ¬(I.sites ⊆ S.sites ∨ I ∈ bad)

open Classical in
/-- The interval `S_* ∪ ⋃_{I ∈ 𝒜} I`, lines 1066 and 1084. -/
noncomputable def hullInterval (S : Interval n) (bad A : Finset (Interval n)) : Interval n :=
  if h : ∃ K : Interval n, K.sites = S.sites ∪ (innerSet S bad ∪ A).biUnion Interval.sites then
    h.choose else S

theorem hullInterval_sites {S : Interval n} {bad A : Finset (Interval n)}
    (hA : A ⊆ outerSet S bad) :
    (hullInterval S bad A).sites = S.sites ∪ (innerSet S bad ∪ A).biUnion Interval.sites := by
  have h : ∃ K : Interval n, K.sites = S.sites ∪ (innerSet S bad ∪ A).biUnion Interval.sites := by
    refine S.exists_biUnion _ fun I hI => ?_
    rcases Finset.mem_union.1 hI with h | h
    · exact (Finset.mem_filter.1 h).2.1
    · exact (Finset.mem_filter.1 (hA h)).2.1
  rw [hullInterval, dite_eq_left h]
  exact h.choose_spec

/-- Lines 1060-1069: conjugation by the rotations with `I` inside `S` or bad preserves the norm and gives an
operator supported in the interval `S_*`, and `S_* \ S` is covered by the bad intervals. -/
theorem conj_innerSet {S : Interval n} {O : Op n} (hO : SupportedIn S.sites O)
    (bad : Finset (Interval n)) :
    ‖(R.prodOn (innerSet S bad))ᴴ * O * R.prodOn (innerSet S bad)‖ = ‖O‖ ∧
      SupportedIn (hullInterval S bad ∅).sites
        ((R.prodOn (innerSet S bad))ᴴ * O * R.prodOn (innerSet S bad)) ∧
      (hullInterval S bad ∅).sites \ S.sites ⊆ bad.biUnion Interval.sites := by
  have e := hullInterval_sites (S := S) (bad := bad) (Finset.empty_subset _)
  rw [Finset.union_empty] at e
  refine ⟨?_, ?_, ?_⟩
  · have hU := R.prodOn_unitary (innerSet S bad)
    rw [CStarRing.norm_mul_mem_unitary (E := Op n) _ hU]
    exact CStarRing.norm_mem_unitary_mul (E := Op n) _ (Unitary.star_mem hU)
  · rw [e]
    have hp : SupportedIn (S.sites ∪ (innerSet S bad).biUnion Interval.sites)
        (R.prodOn (innerSet S bad)) :=
      R.prodOn_supported fun I hI =>
        (Finset.subset_biUnion_of_mem Interval.sites hI).trans Finset.subset_union_right
    exact (hp.conjTranspose.mul (hO.mono Finset.subset_union_left)).mul hp
  · rw [e]
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion] at hx
    obtain ⟨h | ⟨I, hI, hxI⟩, hxS⟩ := hx
    · exact absurd h hxS
    · rcases (Finset.mem_filter.1 hI).2.2 with h | h
      · exact absurd (h hxI) hxS
      · exact Finset.mem_biUnion.2 ⟨I, h, hxI⟩

/-- The term of the expansion with index `𝒜 ⊆ 𝒢`. -/
noncomputable def term (S : Interval n) (bad : Finset (Interval n)) (O : Op n)
    (A : Finset (Interval n)) : Op n :=
  R.deltaOn A ((R.prodOn (innerSet S bad))ᴴ * O * R.prodOn (innerSet S bad))

theorem sites_hull_union {S : Interval n} {bad A : Finset (Interval n)} (hA : A ⊆ outerSet S bad) :
    (hullInterval S bad A).sites = (hullInterval S bad ∅).sites ∪ A.biUnion Interval.sites := by
  rw [hullInterval_sites hA, hullInterval_sites (Finset.empty_subset _)]
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.notMem_empty, or_false]
  constructor
  · rintro (h | ⟨I, h | h, hx⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨I, h, hx⟩)
    · exact Or.inr ⟨I, h, hx⟩
  · rintro ((h | ⟨I, h, hx⟩) | ⟨I, h, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨I, Or.inl h, hx⟩
    · exact Or.inr ⟨I, Or.inr h, hx⟩

/-- Lines 1082-1087: the term with index `𝒜` is supported in the interval `J = S_* ∪ ⋃_{I ∈ 𝒜} I`, and
`|(J \ S) \ 𝓡| ≤ ∑_{I ∈ 𝒜} |I|` for every set `𝓡` that contains the bad intervals. -/
theorem term_supported {S : Interval n} {O : Op n} (hO : SupportedIn S.sites O)
    {bad A : Finset (Interval n)} (hA : A ⊆ outerSet S bad) {𝓡 : Finset (Fin n)}
    (h𝓡 : ∀ I ∈ bad, I.sites ⊆ 𝓡) :
    SupportedIn (hullInterval S bad A).sites (R.term S bad O A) ∧
      uncovered 𝓡 ((hullInterval S bad A).sites \ S.sites) ≤ ∑ I ∈ A, I.len := by
  obtain ⟨-, h2, h3⟩ := R.conj_innerSet hO bad
  refine ⟨?_, ?_⟩
  · rw [sites_hull_union hA]
    exact R.deltaOn_supported h2 A
  · calc _ ≤ (A.biUnion Interval.sites).card := by
          refine Finset.card_le_card fun x hx => ?_
          rw [sites_hull_union hA] at hx
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx
          rcases hx.1.1 with h | h
          · obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.1 (h3 (Finset.mem_sdiff.2 ⟨h, hx.1.2⟩))
            exact absurd (h𝓡 I hI hxI) hx.2
          · exact h
      _ ≤ ∑ I ∈ A, I.sites.card := Finset.card_biUnion_le
      _ = _ := Finset.sum_congr rfl fun I _ => by
          simp only [Interval.sites, Fin.card_Icc, Interval.len]
          have : (I.first : ℕ) ≤ I.last := I.le
          omega

/-- `O_J`: the sum of the terms with `S_* ∪ ⋃_{I ∈ 𝒜} I = J`, line 1096. -/
noncomputable def part (S : Interval n) (bad : Finset (Interval n)) (O : Op n)
    (J : Interval n) : Op n :=
  ∑ A ∈ (outerSet S bad).powerset with hullInterval S bad A = J, R.term S bad O A

theorem subset_hull {S : Interval n} {bad A : Finset (Interval n)} (hA : A ⊆ outerSet S bad) :
    S.sites ⊆ (hullInterval S bad A).sites := by
  rw [hullInterval_sites hA]; exact Finset.subset_union_left

theorem part_supported {S : Interval n} {O : Op n} (hO : SupportedIn S.sites O)
    (bad : Finset (Interval n)) (J : Interval n) : SupportedIn J.sites (R.part S bad O J) := by
  refine SupportedIn.sum fun A hA => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  rw [← hA.2]
  exact (R.term_supported hO hA.1 (𝓡 := Finset.univ) fun _ _ => Finset.subset_univ _).1

theorem conj_total_eq_sum_term {S : Interval n} {O : Op n} (hO : SupportedIn S.sites O)
    (bad : Finset (Interval n)) :
    (R.total)ᴴ * O * R.total = ∑ A ∈ (outerSet S bad).powerset, R.term S bad O A := by
  have hd : Disjoint (innerSet S bad) (outerSet S bad) := by
    rw [Finset.disjoint_left]
    exact fun I h1 h2 => (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2.2
  rw [R.conj_total hO (s := innerSet S bad ∪ outerSet S bad), R.prodOn_union hd, conjTranspose_mul]
  · unfold term
    rw [← conj_prodOn_eq_sum]
    simp only [Matrix.mul_assoc]
  · intro I hI
    by_contra h
    apply hI
    simp only [innerSet, outerSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto

/-- Lines 1096-1100: `U† O U = ∑_{J ⊇ S} O_J` with `O_J` supported in `J`; with `R.adj` for `R` this is the
expansion of `U O U†`. -/
theorem conj_total_eq_sum_part {S : Interval n} {O : Op n} (hO : SupportedIn S.sites O)
    (bad : Finset (Interval n)) :
    (R.total)ᴴ * O * R.total =
      ∑ J : Interval n with S.sites ⊆ J.sites, R.part S bad O J := by
  rw [R.conj_total_eq_sum_term hO bad]
  unfold part
  refine (Finset.sum_fiberwise_of_maps_to (fun A hA => ?_) _).symm
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, subset_hull (Finset.mem_powerset.1 hA)⟩

end RotationSystem

end SpinCorrelations
