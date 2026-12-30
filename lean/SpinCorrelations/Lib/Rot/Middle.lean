module

public import SpinCorrelations.Lib.Rot.Cover
public import SpinCorrelations.Frozen.A1.IIndepFun_disorder
public import SpinCorrelations.Definitions
public import Mathlib.Probability.ConditionalProbability

/-! The middle interval `D = [p, q)` between the two words, the shortened interval `Q`, the intervals that intrude into `Q`, and
independence from an event that uses no coordinate inside `D` (lines 1564-1608). -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory ProbabilityTheory

variable {n : ℕ}

/-- The sites with values `p + h, …, q - h - 1`: `D` for `h = 0`, and `Q` for the `h` of line 1579. -/
def midSites (n p q h : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => p + h ≤ (x : ℕ) ∧ (x : ℕ) + h < q

theorem mem_midSites {p q h : ℕ} {x : Fin n} : x ∈ midSites n p q h ↔ p + h ≤ (x : ℕ) ∧ (x : ℕ) + h < q := by
  simp [midSites]

theorem midSites_subset {p q h h' : ℕ} (hh : h' ≤ h) : midSites n p q h ⊆ midSites n p q h' := fun x hx => by
  rw [mem_midSites] at *; omega

/-- `n - |Q| ≤ p + (n - q) + 2h`. -/
theorem card_compl_midSites_le {p q h : ℕ} (hq : q ≤ n) :
    ((midSites n p q h)ᶜ.card : ℕ) ≤ p + (n - q) + 2 * h := by
  have h1 : (midSites n p q h)ᶜ.map Fin.valEmbedding ⊆ Finset.range (p + h) ∪ Finset.Ico (q - h) n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    rw [Finset.mem_compl, mem_midSites] at hx
    simp only [Fin.valEmbedding_apply, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, Finset.card_range, Nat.card_Ico] at h2
  omega

/-- Lines 1578-1586: an interval that meets `Q` and is not contained in `D` has at least `h` sites. -/
theorem le_len_of_intrudes {p q h : ℕ} {I : Interval n} (h1 : ¬Disjoint I.sites (midSites n p q h))
    (h2 : ¬I.sites ⊆ midSites n p q 0) : h ≤ I.len := by
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 h1
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h2
  rw [Interval.mem_sites] at hx hy
  rw [mem_midSites] at hx' hy'
  have := I.last_eq
  omega

variable {B : Interval n → Set (Disorder n)}

open Classical in
/-- `𝓡_n^int`, lines 1566-1571: the union of the intervals inside `D` whose event occurs. -/
noncomputable def coveredInside (B : Interval n → Set (Disorder n)) (D : Finset (Fin n)) (ω : Disorder n) :
    Finset (Fin n) := Finset.univ.filter fun x => ∃ I : Interval n, I.sites ⊆ D ∧ ω ∈ B I ∧ x ∈ I.sites

/-- The event `X_n`, line 1580: a site of `Q` is covered only by intervals that are not contained in `D`. -/
def intrusion (B : Interval n → Set (Disorder n)) (D Q : Finset (Fin n)) : Set (Disorder n) :=
  {ω | (Q ∩ (coveredSites B ω \ coveredInside B D ω)).Nonempty}

theorem coveredInside_subset (D : Finset (Fin n)) (ω : Disorder n) : coveredInside B D ω ⊆ coveredSites B ω := by
  classical
  intro x hx
  simp only [coveredInside, coveredSites, Finset.mem_filter, Finset.mem_univ, true_and] at *
  obtain ⟨I, _, h1, h2⟩ := hx
  exact ⟨I, h1, h2⟩

/-- Line 1598: `ℓ_n(Q) = Y_n` off `X_n`, and `ℓ_n(Q) ≤ Y_n ≤ n` always, for `Y_n = |Q \ 𝓡_n^int|`. -/
theorem uncovered_eq_of_not_intrusion (D Q : Finset (Fin n)) (ω : Disorder n) :
    (ω ∉ intrusion B D Q → uncovered (coveredSites B ω) Q = uncovered (coveredInside B D ω) Q) ∧
      uncovered (coveredSites B ω) Q ≤ uncovered (coveredInside B D ω) Q ∧ uncovered (coveredInside B D ω) Q ≤ n := by
  refine ⟨fun h => ?_, Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl (coveredInside_subset D ω)),
    (uncovered_le_card _ _).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
  rw [uncovered, uncovered]
  congr 1
  ext x
  simp only [Finset.mem_sdiff, and_congr_right_iff, not_iff_not]
  refine fun hx => ⟨fun h1 => by_contra fun h2 => h ⟨x, ?_⟩, fun h1 => coveredInside_subset D ω h1⟩
  simp [hx, h1, h2]

/-- The union bound of (4.31), lines 1587-1591: `P(X_n) ≤ n² γ^{c h^α}`. -/
theorem prob_intrusion_le {γ α c : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hB : CoverCondition γ α c B) (p q h : ℕ) :
    (disorderMeasure n).real (intrusion B (midSites n p q 0) (midSites n p q h)) ≤
      (n : ℝ) ^ 2 * γ ^ (c * (h : ℝ) ^ α) := by
  classical
  set s : Finset (Interval n) := Finset.univ.filter fun I =>
    ¬Disjoint I.sites (midSites n p q h) ∧ ¬I.sites ⊆ midSites n p q 0
  have h1 : intrusion B (midSites n p q 0) (midSites n p q h) ⊆ ⋃ I ∈ s, B I := by
    rintro ω ⟨x, hx⟩
    simp only [Finset.mem_inter, Finset.mem_sdiff, coveredSites, coveredInside, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and] at hx
    obtain ⟨hQ, ⟨I, hI, hxI⟩, h3⟩ := hx
    refine Set.mem_iUnion₂.2 ⟨I, ?_, hI⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.not_disjoint_iff.2 ⟨x, hxI, hQ⟩, fun hs => h3 I hs hI hxI⟩
  have hcard : (s.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : s.card ≤ n ^ 2 := by
      have h2 : Function.Injective fun I : Interval n => (I.first, I.last) := fun I J h => by
        obtain ⟨h3, h4⟩ := Prod.mk.inj h
        exact Interval.ext h3 h4
      calc s.card ≤ Fintype.card (Interval n) := Finset.card_le_univ s
        _ ≤ Fintype.card (Fin n × Fin n) := Fintype.card_le_of_injective _ h2
        _ = n ^ 2 := by simp [sq]
    exact_mod_cast this
  calc _ ≤ (disorderMeasure n).real (⋃ I ∈ s, B I) := measureReal_mono h1 (measure_ne_top _ _)
    _ ≤ ∑ I ∈ s, (disorderMeasure n).real (B I) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _I ∈ s, γ ^ (c * (h : ℝ) ^ α) := by
        refine Finset.sum_le_sum fun I hI => (hB.prob_le I).trans ?_
        obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 hI).2
        have h4 : (h : ℝ) ≤ I.len := by exact_mod_cast le_len_of_intrudes h2 h3
        exact Real.rpow_le_rpow_of_exponent_ge hγ hγ1
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h4 hα) hc)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-! ### Independence -/

/-- The σ-algebra of the coordinates in `s`. -/
def coordSigma (s : Set (Fin n ⊕ Interval n)) : MeasurableSpace (Disorder n) :=
  ⨆ i ∈ s, MeasurableSpace.comap (fun ω : Disorder n => (ω i : ℝ)) inferInstance

theorem coordSigma_mono {s t : Set (Fin n ⊕ Interval n)} (h : s ⊆ t) : coordSigma s ≤ coordSigma t :=
  biSup_mono h

theorem coordSigma_le (s : Set (Fin n ⊕ Interval n)) :
    coordSigma s ≤ (inferInstance : MeasurableSpace (Disorder n)) :=
  iSup₂_le fun i _ => (measurable_subtypeVal.comp (measurable_pi_apply i)).comap_le

theorem disorderSigma_mono {S T : Finset (Fin n)} (h : S ⊆ T) : disorderSigma S ≤ disorderSigma T :=
  sup_le (iSup₂_le fun x hx => le_sup_of_le_left (le_iSup₂_of_le x (h hx) le_rfl))
    (iSup₂_le fun J hJ => le_sup_of_le_right (le_iSup₂_of_le J (hJ.trans h) le_rfl))

/-- The coordinates of the disorder in `D`: `h_x` for `x ∈ D` and `ξ_J` for `J ⊆ D`. -/
def insideCoords (D : Finset (Fin n)) : Set (Fin n ⊕ Interval n) :=
  {i | Sum.elim (fun x => x ∈ D) (fun J : Interval n => J.sites ⊆ D) i}

theorem disorderSigma_le_coordSigma (D : Finset (Fin n)) : disorderSigma D ≤ coordSigma (insideCoords D) :=
  sup_le (iSup₂_le fun x hx => le_iSup₂_of_le (Sum.inl x) hx le_rfl)
    (iSup₂_le fun J hJ => le_iSup₂_of_le (Sum.inr J) hJ le_rfl)

/-- Coordinates in a set of sites disjoint from `D` are not coordinates inside `D`. -/
theorem insideCoords_subset_compl {S D : Finset (Fin n)} (h : Disjoint S D) : insideCoords S ⊆ (insideCoords D)ᶜ := by
  rintro (x | J) h1 h2
  · exact Finset.disjoint_left.1 h h1 h2
  · exact Finset.disjoint_left.1 h (h1 J.first_mem_sites) (h2 J.first_mem_sites)

/-- Disjoint blocks of coordinates are independent. -/
theorem indep_coordSigma {s t : Set (Fin n ⊕ Interval n)} (h : Disjoint s t) :
    Indep (coordSigma s) (coordSigma t) (disorderMeasure n) :=
  indep_iSup_of_disjoint (fun i => (measurable_subtypeVal.comp (measurable_pi_apply i)).comap_le)
    (iIndepFun_disorder n) h

/-- Lines 1564-1576: `𝓡_n^int` is a function of the disorder in `D`, so it is independent of every event `E` that uses
no coordinate inside `D`. The premise on `E_n` is lines 1508-1519. -/
theorem indepSet_mem_coveredInside {γ α c : ℝ} (hB : CoverCondition γ α c B) {D : Finset (Fin n)} {E : Set (Disorder n)}
    (hE : MeasurableSet[coordSigma (insideCoords D)ᶜ] E) :
    (∀ x, MeasurableSet[disorderSigma D] {ω | x ∈ coveredInside B D ω}) ∧
      ∀ G, MeasurableSet[disorderSigma D] G → IndepSet E G (disorderMeasure n) := by
  classical
  constructor
  · intro x
    have e : {ω | x ∈ coveredInside B D ω} =
        ⋃ I ∈ Finset.univ.filter fun I : Interval n => I.sites ⊆ D ∧ x ∈ I.sites, B I := by
      ext ω
      simp only [coveredInside, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨I, h1, h2, h3⟩; exact ⟨I, ⟨h1, h3⟩, h2⟩
      · rintro ⟨I, ⟨h1, h3⟩, h2⟩; exact ⟨I, h1, h2, h3⟩
    rw [e]
    refine @Finset.measurableSet_biUnion _ _ (disorderSigma D) _ _ fun I hI => ?_
    exact disorderSigma_mono (Finset.mem_filter.1 hI).2.1 _ (hB.measurableSet I)
  · intro G hG
    exact (indep_coordSigma disjoint_compl_left).indepSet_of_measurableSet hE (disorderSigma_le_coordSigma D _ hG)

end SpinCorrelations
