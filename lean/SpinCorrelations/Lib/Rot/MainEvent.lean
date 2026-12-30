module

public import SpinCorrelations.Lib.Rot.Conditional
public import SpinCorrelations.Lib.Prob.WordEvent
public import SpinCorrelations.Lib.Prob.BadEvent
public import SpinCorrelations.Lib.Chain.IntervalSum
public import SpinCorrelations.Lib.Chain.WordFamily
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.C1.ObstructionDist_add_le

/-! The positions of the two words in the obstruction argument, growth of `r` with `n`, and the coordinates used by the event `E_n`
(lines 1496-1519). -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

theorem linear_le_two_pow {j : ℕ} (hj : 8 ≤ j) : 8 * j + 20 ≤ 2 ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]; ring
    omega

/-- `n ≤ 2 r` for `n ≥ 129`: at most half of the sites are lost in `r = n - 4⌈log₂ n⌉ - 10`. -/
theorem le_two_mul_obstructionDist {n : ℕ} (hn : 129 ≤ n) :
    n ≤ 2 * obstructionDist n ∧ 8 * Nat.clog 2 n + 20 ≤ n := by
  have h1 : 8 ≤ Nat.clog 2 n := by
    by_contra h
    have h2 := Nat.le_pow_clog one_lt_two n
    have h3 : 2 ^ Nat.clog 2 n ≤ 2 ^ 7 := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have h4 := linear_le_two_pow h1
  have h5 : 2 ^ (Nat.clog 2 n - 1) < n := by
    have := Nat.pow_pred_clog_lt_self 2 (x := n) (by omega)
    simpa [Nat.pred_eq_sub_one] using this
  unfold obstructionDist
  omega

/-- Lines 1498-1501, 1503-1504: `r + k ≤ n` whenever `r > 0`, and for every `λ > 0` there is `n₁` with `r ≥ 256` and
`2^{14 - 3r} ≤ λ` for all `n ≥ n₁`. -/
theorem exists_obstruction_threshold {lam : ℝ} (h0 : 0 < lam) :
    (∀ n, 0 < obstructionDist n → obstructionDist n + obstructionWordLen n ≤ n) ∧
      ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → 256 ≤ obstructionDist n ∧ (2 : ℝ) ^ (14 - 3 * (obstructionDist n : ℤ)) ≤ lam ∧
        n ≤ 2 * obstructionDist n := by
  refine ⟨fun n h => obstructionDist_add_le h, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / lam)
  refine ⟨512 + 2 * N, fun n hn => ?_⟩
  have h1 := (le_two_mul_obstructionDist (n := n) (by omega)).1
  refine ⟨by omega, ?_, h1⟩
  have h2 : (14 - 3 * (obstructionDist n : ℤ)) ≤ -(N : ℤ) := by omega
  calc (2 : ℝ) ^ (14 - 3 * (obstructionDist n : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ one_le_two h2
    _ = ((2 : ℝ) ^ N)⁻¹ := by rw [zpow_neg, zpow_natCast]
    _ ≤ lam := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div]
        have h3 : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
        linarith

/-- Lines 1503-1506: `I_L` consists of the first `k` sites, `I_R` of the sites `r + 1, …, r + k`, `D_n` of the `r - k` sites
between them, and `n - |D_n| ≤ 8 ⌈log₂ n⌉ + 20 = O(log n)`. -/
theorem obstruction_positions {n : ℕ} (hr : 256 ≤ obstructionDist n) :
    obstructionWordLen n < obstructionDist n ∧ obstructionDist n + obstructionWordLen n ≤ n ∧
      middleSites n 0 = midSites n (obstructionWordLen n) (obstructionDist n) 0 ∧
      (middleSites n 0).card = obstructionDist n - obstructionWordLen n ∧
        n - (middleSites n 0).card ≤ 8 * Nat.clog 2 n + 20 := by
  have h1 := obstructionDist_add_le (n := n) (by omega)
  have h2 : Nat.log 2 (obstructionDist n) ≤ Nat.clog 2 n := (Nat.log_mono_right (by unfold obstructionDist; omega)).trans
    (Nat.log_le_clog 2 n)
  have h3 : obstructionWordLen n < obstructionDist n := by
    have h4 := three_wordLen_le_two_pow (eight_le_log hr)
    have h5 := Nat.pow_log_le_self 2 (x := obstructionDist n) (by omega)
    unfold obstructionWordLen at *
    unfold wordLen at *
    omega
  have h4 : (middleSites n 0).card = obstructionDist n - obstructionWordLen n := by
    rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext y
    simp only [middleSites, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; omega
    · intro hy; exact ⟨⟨y, by omega⟩, by simpa using hy, rfl⟩
  refine ⟨h3, h1, rfl, h4, ?_⟩
  rw [h4]
  unfold obstructionWordLen wordLen at *
  unfold obstructionDist at *
  omega

/-! ### The coordinates used by the event -/

theorem measurable_coord {n : ℕ} {s : Set (Fin n ⊕ Interval n)} {i : Fin n ⊕ Interval n} (hi : i ∈ s) :
    Measurable[coordSigma s] fun ω : Disorder n => (ω i : ℝ) :=
  Measurable.mono (comap_measurable _) (le_iSup₂_of_le i hi le_rfl) le_rfl

theorem measurableSet_two_words {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {x y z : Ω → ℝ} {v v' : Fin m → Ω → ℝ} (w : ℝ)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (hv : ∀ j, Measurable (v j)) (hv' : ∀ j, Measurable (v' j)) :
    MeasurableSet {ω | (3 / 4 ≤ x ω ∧ (1 / 4 ≤ y ω ∧ y ω ≤ 3 / 8) ∧ 1 / 2 ≤ z ω) ∧ (∀ j, |v j ω| ≤ w) ∧ ∀ j, |v' j ω| ≤ w} := by
  have h (u : Fin m → Ω → ℝ) (hu : ∀ j, Measurable (u j)) : MeasurableSet {ω | ∀ j, |u j ω| ≤ w} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (continuous_abs.measurable.comp (hu j)) measurable_const
  exact ((measurableSet_le measurable_const hx).inter (((measurableSet_le measurable_const hy).inter
    (measurableSet_le hy measurable_const)).inter (measurableSet_le measurable_const hz))).inter ((h v hv).inter (h v' hv'))

/-- Lines 1518-1519, 1573-1576: the event of two words, at `a` and at `a + r`, uses the disorder in the two words and `ξ_F` only;
the hull `F` is not contained in `D`, so no coordinate inside `D` is used. -/
theorem measurableSet_twoWordEvent_outside {n : ℕ} (γ : ℝ) {m a r : ℕ} (h : a + (wordLen m + r) ≤ n) (w : ℝ)
    (hr : wordLen m ≤ r) :
    ¬(Interval.ofStartLen a (wordLen m + r) (by unfold wordLen; omega) h).sites ⊆ midSites n (a + wordLen m) (a + r) 0 ∧
      MeasurableSet[coordSigma (insideCoords (midSites n (a + wordLen m) (a + r) 0))ᶜ] (twoWordEvent γ m a r h w) := by
  have hk : 0 < wordLen m := by unfold wordLen; omega
  have hF : ¬(Interval.ofStartLen a (wordLen m + r) (by omega) h).sites ⊆ midSites n (a + wordLen m) (a + r) 0 := by
    intro hs
    have := hs (Interval.first_mem_sites _)
    rw [mem_midSites] at this
    simp only [Interval.ofStartLen] at this
    omega
  have hd (b : ℕ) (hb : b + wordLen m ≤ n) (hab : b = a ∨ b = a + r) :
      Disjoint (Interval.ofStartLen b (wordLen m) hk hb).sites (midSites n (a + wordLen m) (a + r) 0) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Interval.mem_sites] at hx
    rw [mem_midSites] at hx'
    simp only [Interval.ofStartLen] at hx
    omega
  have hle (b : ℕ) (hb : b + wordLen m ≤ n) (hab : b = a ∨ b = a + r) :
      disorderSigma (Interval.ofStartLen b (wordLen m) hk hb).sites ≤
        coordSigma (insideCoords (midSites n (a + wordLen m) (a + r) 0))ᶜ :=
    (disorderSigma_le_coordSigma _).trans (coordSigma_mono (insideCoords_subset_compl (hd b hb hab)))
  have hamp (b : ℕ) (hb : b + wordLen m ≤ n) (hab : b = a ∨ b = a + r) :
      Measurable[coordSigma (insideCoords (midSites n (a + wordLen m) (a + r) 0))ᶜ] fun ω => wordAmplitude ω m b hb :=
    measurable_coord (i := Sum.inr _) (insideCoords_subset_compl (hd b hb hab) (Finset.Subset.refl _))
  have hfld (b : ℕ) (hb : b + wordLen m ≤ n) (hab : b = a ∨ b = a + r) (j : Fin m) :
      Measurable[coordSigma (insideCoords (midSites n (a + wordLen m) (a + r) 0))ᶜ] fun ω => effField γ ω m b hb j :=
    Measurable.mono (measurable_effField_disorderSigma γ m (Interval.ofStartLen b (wordLen m) hk hb)
      (Interval.len_ofStartLen _ _) hb j) (hle b hb hab) le_rfl
  exact ⟨hF, @measurableSet_two_words _ (coordSigma (insideCoords (midSites n (a + wordLen m) (a + r) 0))ᶜ) m _ _ _ _ _ w
    (hamp a (by omega) (Or.inl rfl)) (hamp (a + r) (by omega) (Or.inr rfl)) (measurable_coord (i := Sum.inr _) hF)
    (hfld a (by omega) (Or.inl rfl)) (hfld (a + r) (by omega) (Or.inr rfl))⟩

end SpinCorrelations
