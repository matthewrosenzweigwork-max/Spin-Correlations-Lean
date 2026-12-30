module

public import SpinCorrelations.Lib.Rot.Decay
public import SpinCorrelations.Definitions

/-! Interleaved supports: the bound by the pairs of neighbours belonging to different supports. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {γ : ℝ} {S T : Finset (Fin n)}

/-- Lines 1173-1174: an interval meeting both supports contains `[x,y]` for a pair `(x,y) ∈ 𝒫` of neighbours in
`S_A ∪ S_B` belonging to different supports. -/
theorem exists_consecutivePair (hST : Disjoint S T) {I : Interval n} (hS : ¬Disjoint I.sites S)
    (hT : ¬Disjoint I.sites T) :
    ∃ p ∈ consecutivePairs S T, p.1 ∈ I.sites ∧ p.2 ∈ I.sites := by
  classical
  -- the pairs `(x, y)` in `I` with different supports, `x < y`, at minimal distance
  set s := (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 ∈ I.sites ∧ p.2 ∈ I.sites ∧ p.1 < p.2 ∧ (p.1 ∈ S ∧ p.2 ∈ T ∨ p.1 ∈ T ∧ p.2 ∈ S)
  have hs : s.Nonempty := by
    obtain ⟨x, hx, hxS⟩ := Finset.not_disjoint_iff.1 hS
    obtain ⟨y, hy, hyT⟩ := Finset.not_disjoint_iff.1 hT
    have hne : x ≠ y := fun h => Finset.disjoint_left.1 hST hxS (h ▸ hyT)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(x, y), by simp [s, hx, hy, h, hxS, hyT]⟩
    · exact ⟨(y, x), by simp [s, hx, hy, h, hxS, hyT]⟩
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => (p.2 : ℕ) - (p.1 : ℕ)) hs
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp hmin
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨p, ?_, h1, h2⟩
  simp only [consecutivePairs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨h3, h4, fun z hz hzp => ?_⟩
  have hzI : z ∈ I.sites := by
    rw [Interval.mem_sites] at h1 h2 ⊢
    simp only [Fin.lt_def] at hzp; omega
  have h3' : (p.1 : ℕ) < p.2 := h3
  have hz1 : (p.1 : ℕ) < z := hzp.1
  have hz2 : (z : ℕ) < p.2 := hzp.2
  rw [Finset.mem_union] at hz
  rcases h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases hz with hz | hz
  · have := hmin (z, p.2) ⟨hzI, h2, hzp.2, Or.inl ⟨hz, h6⟩⟩
    simp only at this; omega
  · have := hmin (p.1, z) ⟨h1, hzI, hzp.1, Or.inl ⟨h5, hz⟩⟩
    simp only at this; omega
  · have := hmin (p.1, z) ⟨h1, hzI, hzp.1, Or.inr ⟨h5, hz⟩⟩
    simp only at this; omega
  · have := hmin (z, p.2) ⟨hzI, h2, hzp.2, Or.inr ⟨hz, h6⟩⟩
    simp only at this; omega

variable {W : Interaction} {A B : Op n}

open Classical in
/-- Lines 1174-1186: undoing the rotations on all words of `σ` that meet both supports makes the
covariance vanish (`cov_prodOn_eq_zero`), each undoing changes it by at most `6 ‖U_I - 1‖`, and a bad word costs at most `2`
(`norm_cov_total_le`). Every such word contains a pair of `𝒫`, so almost surely every unit eigenvector satisfies
`|Cov(A,B)| ≤ ∑_{(x,y) ∈ 𝒫} ∑_{I ⊇ [x,y]} (2 · 1_{B_I} + 6 · 1_{B_I^c} ‖U_I - 1‖)`. -/
theorem norm_cov_le_sum_pairs {R : Disorder n → RotationSystem n}
    (𝓑 : Interval n → Set (Disorder n)) (hST : Disjoint S T) (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {ω : Disorder n}
    (hR : EigenvectorsRotated (hamiltonian W γ ω) (R ω)) {v : Config n → ℂ} (hv : braket v v = 1)
    (hE : ∃ E : ℝ, hamiltonian W γ ω *ᵥ v = (E : ℂ) • v) :
    ‖cov v A B‖ ≤ ∑ p ∈ consecutivePairs S T,
      ∑ I : Interval n with p.1 ∈ I.sites ∧ (p.2 ∈ I.sites ∧ I.IsWordLength),
        covWeight R 𝓑 ω I := by
  obtain ⟨σ, c, hc, rfl⟩ := hR v hv hE
  rw [cov_smul hc]
  refine ((R ω).norm_cov_total_le hST hA hB hA1 hB1 (covWeight_spec R 𝓑 ω) σ).trans ?_
  set X := Finset.univ.filter fun I : Interval n =>
    (R ω).occ I σ ∧ ¬Disjoint I.sites S ∧ ¬Disjoint I.sites T with hX
  have hp : ∀ I : Interval n, ∃ p : Fin n × Fin n, I ∈ X →
      p ∈ consecutivePairs S T ∧ p.1 ∈ I.sites ∧ p.2 ∈ I.sites := by
    intro I
    by_cases h : I ∈ X
    · have h' := (Finset.mem_filter.1 h).2
      obtain ⟨p, hp, h1⟩ := exists_consecutivePair hST h'.2.1 h'.2.2
      exact ⟨p, fun _ => ⟨hp, h1⟩⟩
    · exact ⟨(I.first, I.first), fun h' => absurd h' h⟩
  choose p hp using hp
  set f : Interval n → (_ : Fin n × Fin n) × Interval n := fun I => ⟨p I, I⟩
  have hf : Function.Injective f := fun I J h => congrArg Sigma.snd h
  calc _ = ∑ q ∈ X.image f, covWeight R 𝓑 ω q.2 := by
        rw [Finset.sum_image fun _ _ _ _ h => hf h]
    _ ≤ ∑ q ∈ (consecutivePairs S T).sigma fun p => Finset.univ.filter fun I : Interval n =>
          p.1 ∈ I.sites ∧ (p.2 ∈ I.sites ∧ I.IsWordLength), covWeight R 𝓑 ω q.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => covWeight_nonneg R 𝓑 ω q.2
        intro q hq
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hq
        have h := hp I hI
        refine Finset.mem_sigma.2 ⟨h.1, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h.2.1, h.2.2, (R ω).occ_wordLength I σ (Finset.mem_filter.1 hI).2.1⟩
    _ = _ := Finset.sum_sigma _ _ _

/-- Lines 1187-1194, and (3.26), for any choice of unit eigenvectors, indexed by any set: a word
interval containing `x < y` has `k_m > y - x`, so the pair `(x,y)` contributes at most `γ^{(y-x)/6}` to the expectation.
Premises: lines 945-958, 1001-1005 and 1123-1130. -/
theorem lintegral_maxAbsCov_le_pairs (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {R : Disorder n → RotationSystem n}
    {𝓑 : Interval n → Set (Disorder n)} (h𝓑 : ∀ I, MeasurableSet (𝓑 I))
    (hP : ∀ I : Interval n, I.IsWordLength →
      (disorderMeasure n).real (𝓑 I) ≤ γ ^ ((I.len : ℝ) / 3))
    (hgood : ∀ ω I, ω ∉ 𝓑 I → I.IsWordLength → ‖(R ω).U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3))
    (hR : ∀ᵐ ω ∂disorderMeasure n, EigenvectorsRotated (hamiltonian W γ ω) (R ω))
    (hST : Disjoint S T) (hA : SupportedIn S A) (hB : SupportedIn T B)
    (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {κ : Type*} (ψ : Disorder n → κ → Config n → ℂ)
    (hψ : ∀ ω i, braket (ψ ω i) (ψ ω i) = 1 ∧
      ∃ E : ℝ, hamiltonian W γ ω *ᵥ ψ ω i = (E : ℂ) • ψ ω i) :
    ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
      ENNReal.ofReal (∑ p ∈ consecutivePairs S T,
        γ ^ ((((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) / 6)) := by
  classical
  set t : Fin n × Fin n → Finset (Interval n) := fun p => Finset.univ.filter fun I : Interval n =>
    p.1 ∈ I.sites ∧ (p.2 ∈ I.sites ∧ I.IsWordLength)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ q ∈ (consecutivePairs S T).sigma t,
          covWeight R 𝓑 ω q.2) ∂disorderMeasure n := by
        refine lintegral_mono_ae ?_
        filter_upwards [hR] with ω hω
        refine ENNReal.ofReal_le_ofReal (Real.iSup_le (fun i => ?_)
          (Finset.sum_nonneg fun q _ => covWeight_nonneg R 𝓑 ω q.2))
        rw [Finset.sum_sigma]
        exact norm_cov_le_sum_pairs 𝓑 hST hA hB hA1 hB1 hω (hψ ω i).1 (hψ ω i).2
    _ ≤ _ := lintegral_sum_covWeight_le hγ h𝓑 hP hgood ((consecutivePairs S T).sigma t)
        (fun q : (_ : Fin n × Fin n) × Interval n => q.2)
        fun q hq => (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).2.2.2
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.sum_sigma]
        refine Finset.sum_le_sum fun p hp => ?_
        have hlt : (p.1 : ℕ) < p.2 := (Finset.mem_filter.1 hp).2.1
        have h := sum_word_intervals_le_rpow hγ hγ8 p.1 ((p.2 : ℕ) - p.1)
          (fun I => p.2 ∈ I.sites ∧ I.IsWordLength ∧ p.1 ∈ I.sites) fun I hI => ⟨hI.2.1, by
            have h1 := Interval.mem_sites.1 hI.1
            have h2 := Interval.mem_sites.1 hI.2.2
            have := I.last_eq
            omega⟩
        rw [Nat.cast_sub hlt.le] at h
        refine le_trans (le_of_eq ?_) h
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext I
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto

end SpinCorrelations
