module

public import SpinCorrelations.Lib.Rot.Cover
public import SpinCorrelations.Lib.Rot.LocalBound
public import SpinCorrelations.Lib.Rot.Meas
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Map_field
public import SpinCorrelations.Frozen.A1.IIndepFun_disorder

/-! At fixed `γ` and small `c` the cover condition allows `𝓡_n = [1,n]` for every realization. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator ENNReal

variable {n : ℕ} {γ c : ℝ}

theorem measurableSet_field_lt {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) (u : ℝ) :
    MeasurableSet[disorderSigma S] {ω : Disorder n | field ω x < u} := by
  have h : MeasurableSpace.comap (fun ω : Disorder n => field ω x) inferInstance ≤
      disorderSigma S := le_sup_of_le_left (le_iSup₂_of_le x hx le_rfl)
  exact h _ ⟨Set.Iio u, measurableSet_Iio, rfl⟩

theorem prob_field_lt {u : ℝ} (h1 : u ≤ 1) (x : Fin n) :
    disorderMeasure n {ω | field ω x < u} = ENNReal.ofReal u := by
  have hm : Measurable fun ω : Disorder n => field ω x :=
    measurable_subtypeVal.comp (measurable_pi_apply _)
  have := Measure.map_apply (μ := disorderMeasure n) hm (measurableSet_Iio (a := u))
  rw [map_field, Measure.restrict_apply measurableSet_Iio] at this
  rw [show {ω : Disorder n | field ω x < u} = (fun ω => field ω x) ⁻¹' Set.Iio u from rfl, ← this]
  rw [show Set.Iio u ∩ Set.Icc 0 1 = Set.Ico 0 u by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h2, h3, h4⟩; exact ⟨h3, h2⟩
    · rintro ⟨h2, h3⟩; exact ⟨h3, h2, h3.le.trans h1⟩]
  simp

/-- Lines 398-404: with `u = γ^c ≥ 2^{-1/2}`, `P(B_{x}) = u`, `P(B_{[x,x+1]}) = 1 - u² ≤ u² ≤ u^{2^α}`, and the events
depend only on the fields in their interval; so (1.8) holds for every `α ∈ (0,1)`. -/
theorem coverCondition_sureCoverEvent (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c)
    (hu : (√2)⁻¹ ≤ γ ^ c) {α : ℝ} (hα1 : α < 1) :
    CoverCondition γ α c (sureCoverEvent (n := n) (γ ^ c)) := by
  set u := γ ^ c with hu'
  have u0 : 0 < u := Real.rpow_pos_of_pos hγ c
  have u1 : u ≤ 1 := Real.rpow_le_one hγ.le hγ1.le hc.le
  have hu2 : 1 / 2 ≤ u ^ 2 := by
    calc (1 / 2 : ℝ) = (√2)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      _ ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  constructor
  · intro I
    have e : sureCoverEvent (n := n) u I =
        {ω | I.len = 1 ∧ field ω I.first < u} ∪
          {ω | I.len = 2 ∧ ¬(field ω I.first < u ∧ field ω I.last < u)} := by
      ext ω
      simp only [sureCoverEvent, Set.mem_union, Set.mem_ofPred_eq, le_max_iff, not_and_or, not_lt]
    rw [e]
    have h1 := measurableSet_field_lt I.first_mem_sites u
    have h2 := measurableSet_field_lt I.last_mem_sites u
    refine @MeasurableSet.union _ (disorderSigma I.sites) _ _ ?_ ?_
    · by_cases h : I.len = 1
      · simpa only [h, true_and] using h1
      · simp only [h, false_and, Set.ofPred_false]
        exact @MeasurableSet.empty _ (disorderSigma I.sites)
    · by_cases h : I.len = 2
      · simp only [h, true_and]
        exact @MeasurableSet.compl _ _ (disorderSigma I.sites)
          (@MeasurableSet.inter _ (disorderSigma I.sites) _ _ h1 h2)
      · simp only [h, false_and, Set.ofPred_false]
        exact @MeasurableSet.empty _ (disorderSigma I.sites)
  · intro I
    by_cases h1 : I.len = 1
    · have e : sureCoverEvent (n := n) u I = {ω | field ω I.first < u} := by
        ext ω; simp [sureCoverEvent, h1]
      rw [e, measureReal_def, prob_field_lt u1, ENNReal.toReal_ofReal u0.le, h1]
      simp [hu']
    by_cases h2 : I.len = 2
    · have hne : I.first ≠ I.last := by
        intro h
        have := I.last_eq
        rw [← h] at this; omega
      have e : sureCoverEvent (n := n) u I =
          ({ω | field ω I.first < u} ∩ {ω | field ω I.last < u})ᶜ := by
        ext ω
        simp only [sureCoverEvent, h2, Set.mem_ofPred_eq, le_max_iff, Set.mem_compl_iff,
          Set.mem_inter_iff, not_and_or, not_lt]
        simp
      have hm (x : Fin n) : MeasurableSet {ω : Disorder n | field ω x < u} :=
        disorderSigma_le Finset.univ _ (measurableSet_field_lt (Finset.mem_univ x) u)
      have hind : disorderMeasure n ({ω | field ω I.first < u} ∩ {ω | field ω I.last < u}) =
          ENNReal.ofReal u * ENNReal.ofReal u := by
        have h := (iIndepFun_disorder n).indepFun
          (show (Sum.inl I.first : Fin n ⊕ Interval n) ≠ Sum.inl I.last by simpa using hne)
        have h' := h.measure_inter_preimage_eq_mul (Set.Iio u) (Set.Iio u)
          measurableSet_Iio measurableSet_Iio
        have e1 := prob_field_lt u1 I.first
        have e2 := prob_field_lt u1 I.last
        exact h'.trans (congrArg₂ (· * ·) e1 e2)
      rw [e, probReal_compl_eq_one_sub ((hm _).inter (hm _)), measureReal_def, hind,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal u0.le, h2]
      have h3 : u ^ (2 : ℝ) ≤ γ ^ (c * ((2 : ℕ) : ℝ) ^ α) := by
        rw [Real.rpow_mul hγ.le]
        refine Real.rpow_le_rpow_of_exponent_ge u0 u1 ?_
        calc ((2 : ℕ) : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := by
              rw [Nat.cast_ofNat]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
          _ = 2 := Real.rpow_one 2
      rw [Real.rpow_two] at h3
      nlinarith
    · have e : sureCoverEvent (n := n) u I = ∅ := by
        ext ω; simp [sureCoverEvent, h1, h2]
      rw [e, measureReal_empty]
      positivity

/-- Lines 396-397, 403: for `n ≥ 2` every site is covered, for every realization: either `h_x < u`, or the event of
the bond of `x` and a neighbour occurs. -/
theorem coveredSites_sureCoverEvent (u : ℝ) (hn : 2 ≤ n) (ω : Disorder n) :
    coveredSites (sureCoverEvent u) ω = Finset.univ := by
  classical
  ext x
  simp only [coveredSites, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  by_cases h : field ω x < u
  · refine ⟨⟨x, x, le_rfl⟩, Or.inl ⟨by simp [Interval.len], h⟩, ?_⟩
    rw [Interval.mem_sites]; simp
  · rw [not_lt] at h
    by_cases hx : (x : ℕ) + 1 < n
    · refine ⟨⟨x, ⟨x + 1, hx⟩, by simp [Fin.le_def]⟩, Or.inr ⟨by simp [Interval.len], ?_⟩, ?_⟩
      · exact h.trans (le_max_left _ _)
      · rw [Interval.mem_sites]; simp
    · have hx' : 1 ≤ (x : ℕ) := by omega
      refine ⟨⟨⟨x - 1, by omega⟩, x, by simp [Fin.le_def]⟩, Or.inr ⟨?_, ?_⟩, ?_⟩
      · simp only [Interval.len]; omega
      · exact h.trans (le_max_right _ _)
      · rw [Interval.mem_sites]; simp

/-- The whole chain as an interval. -/
def fullInterval (hn : 0 < n) : Interval n := ⟨⟨0, hn⟩, ⟨n - 1, by omega⟩, by simp [Fin.le_def]⟩

theorem fullInterval_sites (hn : 0 < n) : (fullInterval hn).sites = Finset.univ := by
  ext x
  have := x.2
  simp only [Interval.mem_sites, fullInterval, Finset.mem_univ, iff_true]; omega

theorem fullInterval_len (hn : 0 < n) : (fullInterval hn).len = n := by
  simp only [Interval.len, fullInterval]; omega

theorem norm_unitary_conj {U : Op n} (hU : U ∈ unitaryGroup (Config n) ℂ) (O : Op n) :
    ‖Uᴴ * O * U‖ = ‖O‖ ∧ ‖U * O * Uᴴ‖ = ‖O‖ := by
  constructor
  · rw [CStarRing.norm_mul_mem_unitary (E := Op n) _ hU]
    exact CStarRing.norm_mem_unitary_mul (E := Op n) _ (Unitary.star_mem hU)
  · have h := CStarRing.norm_mul_mem_unitary (E := Op n) (U * O) (Unitary.star_mem hU)
    exact h.trans (CStarRing.norm_mem_unitary_mul (E := Op n) _ hU)

/-- A sum over the intervals containing `S` of a family that vanishes except on the full interval. -/
theorem sum_only_full {M : Type*} [AddCommMonoid M] (hn : 0 < n) (S : Finset (Fin n))
    (f : Interval n → M) (hf : ∀ I, I ≠ fullInterval hn → f I = 0) :
    ∑ I : Interval n with S ⊆ I.sites, f I = f (fullInterval hn) := by
  refine Finset.sum_eq_single _ (fun I _ h => hf I h) fun h => absurd ?_ h
  simp [fullInterval_sites]

theorem uncovered_univ (S : Finset (Fin n)) : uncovered Finset.univ S = 0 := by
  simp [uncovered]

/-- Lines 405-406: with `𝓡 = [1,n]` and only the term of the full interval, the locality estimate holds with constant
`1` for both conjugations of every observable. -/
theorem isLocalDecomposition_full (hn : 0 < n) {U : Op n} (hU : U ∈ unitaryGroup (Config n) ℂ)
    (S : Interval n) (O : Op n) :
    IsLocalDecomposition γ c 1 Finset.univ U S O
      (fun J => if J = fullInterval hn then U * O * Uᴴ else 0)
      (fun J => if J = fullInterval hn then Uᴴ * O * U else 0) where
  supported₁ J _ := by
    split_ifs with h
    · rw [h, fullInterval_sites]; exact supportedIn_univ _
    · exact SupportedIn.zero
  supported₂ J _ := by
    split_ifs with h
    · rw [h, fullInterval_sites]; exact supportedIn_univ _
    · exact SupportedIn.zero
  sum₁ := by rw [sum_only_full hn _ _ fun I h => by simp [h]]; simp
  sum₂ := by rw [sum_only_full hn _ _ fun I h => by simp [h]]; simp
  weighted_le := by
    rw [sum_only_full hn _ _ fun I h => by simp [h]]
    simp [uncovered_univ, norm_unitary_conj hU]

/-- Lines 404-405: with `𝓡_n = [1,n]` and only the term `A_{x,[1,n]} = U† J_x U`, (1.9) holds with `C_n = 1`, for
every unitary `U`. The premise `‖J_x‖ ≤ 1` comes from `opJ_properties`. -/
theorem translateLocality_full (hn : 0 < n) {B : Interval n → Set (Disorder n)}
    (hB : ∀ ω, coveredSites B ω = Finset.univ) {U : Disorder n → Op n}
    (hU : ∀ ω, U ω ∈ unitaryGroup (Config n) ℂ) (hJ : ∀ x h, ‖opJAt n x h‖ ≤ 1) :
    TranslateLocality γ c B U (fun x I ω => if h : x + 2 ≤ n then
      (if I = fullInterval hn then (U ω)ᴴ * opJAt n x h * U ω else 0) else 0) fun _ => 1 := by
  refine Filter.Eventually.of_forall fun ω x h => ?_
  simp only [h, dite_true]
  refine ⟨fun I _ => ?_, ?_, ?_⟩
  · split_ifs with h'
    · rw [h', fullInterval_sites]; exact supportedIn_univ _
    · exact SupportedIn.zero
  · rw [sum_only_full hn _ _ fun I h => by simp [h]]; simp
  · rw [sum_only_full hn _ _ fun I h => by simp [h]]
    simp only [hB ω, uncovered_univ, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul, if_true,
      norm_unitary_conj (hU ω)]
    exact ENNReal.ofReal_le_one.2 (hJ x h)

end SpinCorrelations
