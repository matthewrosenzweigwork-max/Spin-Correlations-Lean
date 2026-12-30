module

public import SpinCorrelations.Lib.Rot.Instance

/-! The printed members of the sums over the word lengths in the decay estimates, at `λ = 0`: lines 1153-1159 and 1187-1194. The sums
`∑_{m ≥ 8, k_m ≥ d}` and `∑_{m ≥ 8, k_m > y-x}` are infinite series over the `m` with the printed conditions. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {γ : ℝ}

/-- `j ↦ j + 8`. -/
def sizeEquiv : ℕ ≃ {m : ℕ // 8 ≤ m} where
  toFun j := ⟨j + 8, Nat.le_add_left 8 j⟩
  invFun m := m - 8
  left_inv j := Nat.add_sub_cancel j 8
  right_inv m := Subtype.ext (Nat.sub_add_cancel m.2)

theorem hasSum_wordLen_two : HasSum (fun m : {m : ℕ // 8 ≤ m} => (wordLen m : ℝ) * (2 : ℝ) ^ (-((wordLen m : ℝ) / 2)))
    ((2 : ℝ)⁻¹ ^ 21 * (56 + 16 / 9)) :=
  sizeEquiv.hasSum_iff.1 hasSum_wordLen_shift

theorem summable_wordLen_sixth (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    Summable fun m : {m : ℕ // 8 ≤ m} => (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => wordLen_mul_rpow_le hγ hγ8 m) hasSum_wordLen_two.summable

/-- The numerical chain in lines 1155-1157 and 1192-1193, for a condition `p` on `m` that implies `k_m ≥ a`. -/
theorem wordLen_series_chain (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {p : ℕ → Prop} {a : ℝ} (hp : ∀ m, p m → a ≤ wordLen m) :
    Summable (fun m : {m : ℕ // 8 ≤ m ∧ p m} => (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      20 * ∑' m : {m : ℕ // 8 ≤ m ∧ p m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤
        20 * γ ^ (a / 6) * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6) ∧
      20 * γ ^ (a / 6) * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6) ≤
        20 * γ ^ (a / 6) * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * (2 : ℝ) ^ (-((wordLen m : ℝ) / 2)) ∧
      20 * γ ^ (a / 6) * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * (2 : ℝ) ^ (-((wordLen m : ℝ) / 2)) ≤ γ ^ (a / 6) := by
  have ha : 0 < γ ^ (a / 6) := Real.rpow_pos_of_pos hγ _
  have hs := (summable_wordLen_sixth hγ hγ8).mul_left (γ ^ (a / 6))
  let i : {m : ℕ // 8 ≤ m ∧ p m} → {m : ℕ // 8 ≤ m} := fun m => ⟨m, m.2.1⟩
  have hi : Function.Injective i := fun m m' h => Subtype.ext (show (i m).1 = (i m').1 from congrArg Subtype.val h)
  have h1 : ∀ m : {m : ℕ // 8 ≤ m ∧ p m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤
      γ ^ (a / 6) * ((wordLen (i m) : ℝ) * γ ^ ((wordLen (i m) : ℝ) / 6)) := fun m => by
    have h2 := hp m m.2.2
    change _ ≤ γ ^ (a / 6) * ((wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6))
    rw [mul_left_comm, ← Real.rpow_add hγ]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_ge hγ (hγ8.trans (by norm_num)) (by linarith)
  have hs1 : Summable fun m : {m : ℕ // 8 ≤ m ∧ p m} => (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) h1 (hs.comp_injective hi)
  refine ⟨hs1, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← tsum_mul_left (a := γ ^ (a / 6))]
    exact mul_le_mul_of_nonneg_left (hs1.tsum_le_tsum_of_inj i hi (fun m _ => mul_nonneg ha.le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hγ.le _))) h1 hs) (by norm_num)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (summable_wordLen_sixth hγ hγ8).tsum_le_tsum (fun m => wordLen_mul_rpow_le hγ hγ8 m) hasSum_wordLen_two.summable
  · rw [hasSum_wordLen_two.tsum_eq]
    nlinarith

open Classical in
/-- At most `k_m` word intervals of length `k_m` contain `x`, so their sum is bounded by the series over all `m` with the condition. -/
theorem sum_word_intervals_le_series (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (x : Fin n) (q : Interval n → Prop) (d : ℕ)
    (hq : ∀ I, q I → I.IsWordLength ∧ d ≤ I.len) :
    ∑ I : Interval n with x ∈ I.sites ∧ q I, 20 * γ ^ ((I.len : ℝ) / 3) ≤
      20 * ∑' m : {m : ℕ // 8 ≤ m ∧ d ≤ wordLen m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) := by
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (sum_word_intervals_le x q (f := fun j => γ ^ ((j : ℝ) / 3)) (fun _ => by positivity) hq).trans ?_
  have hs := (wordLen_series_chain hγ hγ8 (p := fun m => d ≤ wordLen m) (a := d) fun m hm => Nat.cast_le.2 hm).1
  have h1 : ∀ m ∈ (Finset.Icc 8 n).filter (fun m => d ≤ wordLen m), 8 ≤ m ∧ d ≤ wordLen m := fun m hm =>
    ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1, (Finset.mem_filter.1 hm).2⟩
  refine le_trans (le_of_eq (Finset.sum_subtype_of_mem (fun m => (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) h1).symm) ?_
  exact hs.sum_le_tsum _ fun m _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hγ.le _)

variable (F : WordFamily) {S T : Finset (Fin n)} {A B : Op n}

/-- Lines 1153-1159, all printed members, for a family without bridges (`λ = 0`; the main family is `mainFamily 0`) and any choice of unit
eigenvectors, with `d` the number of sites of the separating interval:
`E max |Cov| ≤ 20 ∑_{m ≥ 8, k_m ≥ d} k_m γ^{k_m/3} ≤ 20 γ^{d/6} ∑_{m ≥ 8} k_m 2^{-k_m/2} ≤ γ^{d/6}`. -/
theorem WordFamily.decay_members (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {K : Interval n} (hK : OppositeSides K S T)
    (hA : SupportedIn S A) (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {κ : Type*} (ψ : Disorder n → κ → Config n → ℂ)
    (hψ : ∀ ω i, braket (ψ ω i) (ψ ω i) = 1 ∧ ∃ E : ℝ, hamiltonian F.toW γ ω *ᵥ ψ ω i = (E : ℂ) • ψ ω i) :
    ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (20 * ∑' m : {m : ℕ // 8 ≤ m ∧ K.len ≤ wordLen m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      20 * ∑' m : {m : ℕ // 8 ≤ m ∧ K.len ≤ wordLen m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤
        20 * γ ^ ((K.len : ℝ) / 6) * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * (2 : ℝ) ^ (-((wordLen m : ℝ) / 2)) ∧
      20 * γ ^ ((K.len : ℝ) / 6) * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * (2 : ℝ) ^ (-((wordLen m : ℝ) / 2)) ≤ γ ^ ((K.len : ℝ) / 6) := by
  classical
  obtain ⟨-, h1, h2, h3⟩ := wordLen_series_chain hγ hγ8 (p := fun m => K.len ≤ wordLen m) (a := K.len) fun m hm => by exact_mod_cast hm
  refine ⟨?_, h1.trans h2, h3⟩
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ I : Interval n with K.first ∈ I.sites ∧ (I.IsWordLength ∧ K.len ≤ I.len),
          covWeight (F.rotation wordRotation γ) (badEvent γ) ω I) ∂disorderMeasure n := by
        refine lintegral_mono_ae ?_
        filter_upwards [F.ae_eigenvectorsRotated wordRotation hb hγ.le] with ω hω
        refine ENNReal.ofReal_le_ofReal (Real.iSup_le (fun i => ?_) (Finset.sum_nonneg fun I _ => covWeight_nonneg _ _ ω I))
        exact norm_cov_le_sum_covWeight (badEvent γ) hK hA hB hA1 hB1 K.first_mem_sites hω (hψ ω i).1 (hψ ω i).2
    _ ≤ _ := lintegral_sum_covWeight_le hγ (fun I => disorderSigma_le _ _ (measurableSet_badEvent γ I)) (fun I _ => prob_badEvent_le_third hγ hγ8 I)
        (F.rotation_near wordRotation hγ hγ8) _ (fun I => I) fun I hI => (Finset.mem_filter.1 hI).2.2.1
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 := sum_word_intervals_le_series hγ hγ8 K.first (fun I => I.IsWordLength ∧ K.len ≤ I.len) K.len fun _ h => h
        refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h4
        ext I
        simp only [Finset.mem_filter]

open Classical in
/-- Lines 1187-1194, all printed members, for `x < y`, in particular for `(x,y) ∈ 𝒫`, and any word family: a word interval containing `[x,y]` has
length `k_m > y - x`; there are at most `k_m - (y-x) ≤ k_m` choices of its left endpoint; and the contribution of the pair to the expectation is at most
`20 ∑_{m ≥ 8, k_m > y-x} k_m γ^{k_m/3} ≤ γ^{(y-x)/6} 20 ∑_{m ≥ 8} k_m γ^{k_m/6} ≤ γ^{(y-x)/6}`. -/
theorem WordFamily.pair_members (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {x y : Fin n} (hxy : x < y) :
    (∀ I : Interval n, Finset.Icc x y ⊆ I.sites → (y : ℕ) - x < I.len) ∧
      (∀ k : ℕ, ((Finset.univ.filter fun I : Interval n => I.len = k ∧ Finset.Icc x y ⊆ I.sites).image Interval.first).card ≤ k - ((y : ℕ) - x) ∧
        (Finset.univ.filter fun I : Interval n => I.len = k ∧ Finset.Icc x y ⊆ I.sites).card ≤ k) ∧
      ∫⁻ ω, ENNReal.ofReal (∑ I : Interval n with Finset.Icc x y ⊆ I.sites ∧ I.IsWordLength,
          covWeight (F.rotation wordRotation γ) (badEvent γ) ω I) ∂disorderMeasure n ≤
        ENNReal.ofReal (20 * ∑' m : {m : ℕ // 8 ≤ m ∧ (y : ℕ) - x < wordLen m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      20 * ∑' m : {m : ℕ // 8 ≤ m ∧ (y : ℕ) - x < wordLen m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤
        γ ^ ((((y : ℕ) : ℝ) - ((x : ℕ) : ℝ)) / 6) * (20 * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6)) ∧
      γ ^ ((((y : ℕ) : ℝ) - ((x : ℕ) : ℝ)) / 6) * (20 * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6)) ≤
        γ ^ ((((y : ℕ) : ℝ) - ((x : ℕ) : ℝ)) / 6) := by
  have hlt : (x : ℕ) < y := hxy
  have hsub : ∀ I : Interval n, Finset.Icc x y ⊆ I.sites ↔ (I.first : ℕ) ≤ x ∧ (y : ℕ) ≤ I.last := fun I =>
    Finset.Icc_subset_Icc_iff hxy.le
  have hlen : ∀ I : Interval n, Finset.Icc x y ⊆ I.sites → (y : ℕ) - x < I.len := fun I hI => by
    have h1 := (hsub I).1 hI
    have := I.last_eq
    omega
  have hmem : ∀ I : Interval n, Finset.Icc x y ⊆ I.sites → x ∈ I.sites := fun I hI => hI (Finset.mem_Icc.2 ⟨le_rfl, hxy.le⟩)
  obtain ⟨-, h1, h2, h3⟩ := wordLen_series_chain hγ hγ8 (p := fun m => (y : ℕ) - x < wordLen m) (a := ((y : ℕ) : ℝ) - ((x : ℕ) : ℝ)) fun m hm => by
    rw [← Nat.cast_sub hlt.le]; exact_mod_cast hm.le
  have e : ∀ z a : ℝ, 20 * z * a = z * (20 * a) := fun z a => by ring
  rw [e] at h1 h2
  refine ⟨hlen, fun k => ⟨?_, ?_⟩, ?_, h1, h2.trans h3⟩
  · refine (Finset.card_le_card_of_injOn (t := Finset.Ico ((y : ℕ) + 1) (x + k + 1)) (fun a : Fin n => (a : ℕ) + k) ?_ ?_).trans ?_
    · intro a ha
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 hI
      have h6 := (hsub I).1 h5
      have := I.last_eq
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro a _ b _ hab
      exact Fin.ext (Nat.add_right_cancel hab)
    · rw [Nat.card_Ico]; omega
  · refine le_trans (Finset.card_le_card fun I hI => ?_) (card_intervals_mem_le x k)
    obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 hI
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h4, hmem I h5⟩
  · refine (lintegral_sum_covWeight_le hγ (fun I => disorderSigma_le _ _ (measurableSet_badEvent γ I)) (fun I _ => prob_badEvent_le_third hγ hγ8 I)
      (F.rotation_near wordRotation hγ hγ8) _ (fun I => I) fun I hI => (Finset.mem_filter.1 hI).2.2).trans (ENNReal.ofReal_le_ofReal ?_)
    have h7 := sum_word_intervals_le_series hγ hγ8 x (fun I => Finset.Icc x y ⊆ I.sites ∧ I.IsWordLength) ((y : ℕ) - x + 1) fun I hI => ⟨hI.2, hlen I hI.1⟩
    refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h7
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hI => ⟨hmem I hI.1, hI⟩, fun hI => hI.2⟩

end SpinCorrelations

end
