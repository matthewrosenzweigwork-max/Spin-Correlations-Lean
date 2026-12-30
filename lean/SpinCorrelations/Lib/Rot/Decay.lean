module

public import SpinCorrelations.Lib.Rot.CovRot
public import SpinCorrelations.Definitions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exponential decay of the eigenstate correlations: the almost sure bound and its expectation. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {γ : ℝ}

open Classical in
/-- The summand of (3.24), lines 1144-1150: `2` on `B_I`, `6 ‖U_I - 1‖` off `B_I`. -/
noncomputable def covWeight (R : Disorder n → RotationSystem n) (B : Interval n → Set (Disorder n))
    (ω : Disorder n) (I : Interval n) : ℝ :=
  if ω ∈ B I then 2 else 6 * ‖(R ω).U I - 1‖

theorem covWeight_nonneg (R : Disorder n → RotationSystem n) (B : Interval n → Set (Disorder n))
    (ω : Disorder n) (I : Interval n) : 0 ≤ covWeight R B ω I := by
  unfold covWeight; split_ifs <;> positivity

theorem covWeight_spec (R : Disorder n → RotationSystem n) (B : Interval n → Set (Disorder n))
    (ω : Disorder n) (I : Interval n) :
    2 ≤ covWeight R B ω I ∨ 6 * ‖(R ω).U I - 1‖ ≤ covWeight R B ω I := by
  unfold covWeight; split_ifs
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl

/-- Lines 1151-1152: each summand has expectation at most `(2 + 18) γ^{k_m/3}`, so a sum over any finite family of
word intervals has (upper) expectation at most `∑ 20 γ^{|I|/3}`. At most `k_m` intervals of length `k_m` contain a site by
`card_intervals_mem_le`. The premises are lines 945-958 and 1001-1005. -/
theorem lintegral_sum_covWeight_le (hγ : 0 < γ) {R : Disorder n → RotationSystem n}
    {B : Interval n → Set (Disorder n)} (hB : ∀ I, MeasurableSet (B I))
    (hP : ∀ I : Interval n, I.IsWordLength →
      (disorderMeasure n).real (B I) ≤ γ ^ ((I.len : ℝ) / 3))
    (hgood : ∀ ω I, ω ∉ B I → I.IsWordLength → ‖(R ω).U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3))
    {ι : Type*} (s : Finset ι) (J : ι → Interval n) (hJ : ∀ i ∈ s, (J i).IsWordLength) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ s, covWeight R B ω (J i)) ∂disorderMeasure n ≤
      ENNReal.ofReal (∑ i ∈ s, 20 * γ ^ (((J i).len : ℝ) / 3)) := by
  set g : ι → Disorder n → ℝ := fun i ω =>
    (B (J i)).indicator (fun _ => (2 : ℝ)) ω + 18 * γ ^ (((J i).len : ℝ) / 3)
  have hg0 (i : ι) (ω : Disorder n) : 0 ≤ g i ω :=
    add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_two) ω) (by positivity)
  have h1 (i : ι) (hi : i ∈ s) (ω : Disorder n) : covWeight R B ω (J i) ≤ g i ω := by
    unfold covWeight
    split_ifs with h
    · simp only [g, Set.indicator_of_mem h]
      linarith [Real.rpow_pos_of_pos hγ (((J i).len : ℝ) / 3)]
    · simp only [g, Set.indicator_of_notMem h]
      linarith [hgood ω (J i) h (hJ i hi)]
  have hint (i : ι) : Integrable (g i) (disorderMeasure n) :=
    ((integrable_const (2 : ℝ)).indicator (hB _)).add (integrable_const _)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ i ∈ s, g i ω) ∂disorderMeasure n :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i hi => h1 i hi ω)
    _ = ENNReal.ofReal (∫ ω, ∑ i ∈ s, g i ω ∂disorderMeasure n) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => hint i)
          (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun i _ => hg0 i ω)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_finsetSum _ fun i _ => hint i]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [integral_add ((integrable_const (2 : ℝ)).indicator (hB _)) (integrable_const _),
          integral_indicator_const _ (hB _)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        linarith [hP (J i) (hJ i hi)]

/-- Lines 1153-1159: `20 ∑_{m ≥ 8, k_m ≥ d} k_m γ^{k_m/3} ≤ 20 γ^{d/6} ∑_m k_m γ^{k_m/6} ≤ γ^{d/6}`, here for the sum
over the word intervals of length at least `d` that contain a site `x`. -/
theorem sum_word_intervals_le_rpow (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (x : Fin n) (d : ℕ)
    (p : Interval n → Prop) [DecidablePred fun I : Interval n => x ∈ I.sites ∧ p I]
    (hp : ∀ I, p I → I.IsWordLength ∧ d ≤ I.len) :
    ∑ I : Interval n with x ∈ I.sites ∧ p I, 20 * γ ^ ((I.len : ℝ) / 3) ≤ γ ^ ((d : ℝ) / 6) := by
  classical
  have h1 := sum_word_intervals_le x p (f := fun j => γ ^ ((j : ℝ) / 3))
    (fun _ => by positivity) hp
  have h2 : ∑ m ∈ (Finset.Icc 8 n).filter (fun m => d ≤ wordLen m),
      (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤ γ ^ ((d : ℝ) / 6) * (3 * (10 : ℝ)⁻¹ ^ 5) := by
    calc _ ≤ ∑ m ∈ (Finset.Icc 8 n).filter (fun m => d ≤ wordLen m),
          γ ^ ((d : ℝ) / 6) * ((wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hd : (d : ℝ) ≤ wordLen m := by exact_mod_cast (Finset.mem_filter.1 hm).2
          rw [mul_left_comm, ← Real.rpow_add hγ]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.rpow_le_rpow_of_exponent_ge hγ (hγ8.trans (by norm_num)) (by linarith)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (sum_wordLen_le hγ hγ8 fun m hm => ?_) (by positivity)
          exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
  have h3 := Real.rpow_pos_of_pos hγ ((d : ℝ) / 6)
  rw [← Finset.mul_sum]
  have h4 : ∑ I : Interval n with x ∈ I.sites ∧ p I, γ ^ ((I.len : ℝ) / 3) ≤
      γ ^ ((d : ℝ) / 6) * (3 * (10 : ℝ)⁻¹ ^ 5) := by
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  nlinarith

/-- The premise supplied by lines 1123-1130: every unit eigenvector of `H` is a phase times some `U|σ⟩`. -/
def EigenvectorsRotated (H : Op n) (R : RotationSystem n) : Prop :=
  ∀ v : Config n → ℂ, braket v v = 1 → (∃ E : ℝ, H *ᵥ v = (E : ℂ) • v) →
    ∃ (σ : Config n) (c : ℂ), star c * c = 1 ∧ v = c • (R.total *ᵥ ket σ)

variable {W : Interaction} {K : Interval n} {S T : Finset (Fin n)} {A B : Op n}

open Classical in
/-- Lines 1144-1150, (3.24): for `x` in the separating interval `K` of `d` sites, almost surely every unit
eigenvector satisfies `|Cov(A,B)| ≤ ∑_{I ∋ x, |I| = k_m ≥ d} (2 · 1_{B_I} + 6 · 1_{B_I^c} ‖U_I - 1‖)`. The null set is that of the
premise lines 1123-1130. -/
theorem norm_cov_le_sum_covWeight {R : Disorder n → RotationSystem n}
    (𝓑 : Interval n → Set (Disorder n))
    (hK : OppositeSides K S T) (hA : SupportedIn S A) (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1)
    (hB1 : ‖B‖ ≤ 1) {x : Fin n} (hx : x ∈ K.sites) {ω : Disorder n}
    (hR : EigenvectorsRotated (hamiltonian W γ ω) (R ω)) {v : Config n → ℂ} (hv : braket v v = 1)
    (hE : ∃ E : ℝ, hamiltonian W γ ω *ᵥ v = (E : ℂ) • v) :
    ‖cov v A B‖ ≤ ∑ I : Interval n with x ∈ I.sites ∧ (I.IsWordLength ∧ K.len ≤ I.len),
      covWeight R 𝓑 ω I := by
  obtain ⟨σ, c, hc, rfl⟩ := hR v hv hE
  rw [cov_smul hc]
  refine ((R ω).norm_cov_total_le hK.disjoint hA hB hA1 hB1 (covWeight_spec R 𝓑 ω) σ).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun I _ _ => covWeight_nonneg R 𝓑 ω I
  intro I hI
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
  have h := hK.subset hI.2.1 hI.2.2
  refine ⟨h hx, (R ω).occ_wordLength I σ hI.1, ?_⟩
  have h1 := Interval.sites_subset.1 h
  have := I.last_eq; have := K.last_eq
  omega

/-- The decay estimate (1.5) with `C = 1`, `c = 1/6`, lines 1144-1160, for any choice of unit eigenvectors, indexed by any
set (so for the full and for the neutral eigenbasis), under the premises lines 945-958, 1001-1005 and 1123-1130. -/
theorem lintegral_maxAbsCov_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {R : Disorder n → RotationSystem n}
    {𝓑 : Interval n → Set (Disorder n)} (h𝓑 : ∀ I, MeasurableSet (𝓑 I))
    (hP : ∀ I : Interval n, I.IsWordLength →
      (disorderMeasure n).real (𝓑 I) ≤ γ ^ ((I.len : ℝ) / 3))
    (hgood : ∀ ω I, ω ∉ 𝓑 I → I.IsWordLength → ‖(R ω).U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3))
    (hR : ∀ᵐ ω ∂disorderMeasure n, EigenvectorsRotated (hamiltonian W γ ω) (R ω))
    (hK : OppositeSides K S T) (hA : SupportedIn S A) (hB : SupportedIn T B)
    (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {κ : Type*} (ψ : Disorder n → κ → Config n → ℂ)
    (hψ : ∀ ω i, braket (ψ ω i) (ψ ω i) = 1 ∧
      ∃ E : ℝ, hamiltonian W γ ω *ᵥ ψ ω i = (E : ℂ) • ψ ω i) :
    ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
      ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) := by
  classical
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ I : Interval n with K.first ∈ I.sites ∧
          (I.IsWordLength ∧ K.len ≤ I.len), covWeight R 𝓑 ω I) ∂disorderMeasure n := by
        refine lintegral_mono_ae ?_
        filter_upwards [hR] with ω hω
        refine ENNReal.ofReal_le_ofReal (Real.iSup_le (fun i => ?_)
          (Finset.sum_nonneg fun I _ => covWeight_nonneg R 𝓑 ω I))
        exact norm_cov_le_sum_covWeight 𝓑 hK hA hB hA1 hB1 K.first_mem_sites hω (hψ ω i).1 (hψ ω i).2
    _ ≤ _ := lintegral_sum_covWeight_le hγ h𝓑 hP hgood _ (fun I => I)
        fun I hI => (Finset.mem_filter.1 hI).2.2.1
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (sum_word_intervals_le_rpow hγ hγ8 K.first K.len _ fun _ h => h)

end SpinCorrelations
