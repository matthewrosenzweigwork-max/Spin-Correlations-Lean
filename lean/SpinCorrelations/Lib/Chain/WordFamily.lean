module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

/-!
# One helper for the three families of interactions

`mainW`, `agreeW R` and `fastW` have the same form: words of sizes `size j`, `j ≥ j₀`, bridge distances
`2 ^ ex j ≤ r < 2 ^ (ex j + 1)`, and one weight for each of the two rules at length `ℓ`. This helper belongs to the formalization only; no main theorem mentions it.
-/

@[expose] public section

namespace SpinCorrelations

/-- Helper: the data of an interaction built from words and bridges. The word weight lies in
`(0,1]`; the bridge weight (it contains `λ` and a possible cut-off) is unrestricted, see `BridgeLeOne`. -/
structure WordFamily where
  /-- The first index. -/
  j₀ : ℕ
  /-- The word size `m` of index `j`. -/
  size : ℕ → ℕ
  /-- The bridge distances of index `j` are `2 ^ ex j ≤ r < 2 ^ (ex j + 1)`. -/
  ex : ℕ → ℕ
  /-- The weight of a word on `ℓ` sites. -/
  wordWt : ℕ → ℝ
  /-- The weight of a bridge on `ℓ` sites. -/
  bridgeWt : ℕ → ℝ
  size_ge : ∀ j, j₀ ≤ j → 8 ≤ size j
  le_size : ∀ j, j₀ ≤ j → j ≤ size j
  size_inj : ∀ i j, j₀ ≤ i → j₀ ≤ j → size i = size j → i = j
  bridge_inj : ∀ i j r s, j₀ ≤ i → j₀ ≤ j → r ∈ Finset.Ico (2 ^ ex i) (2 ^ (ex i + 1)) →
    s ∈ Finset.Ico (2 ^ ex j) (2 ^ (ex j + 1)) → wordLen (size i) + r = wordLen (size j) + s → i = j
  room : ∀ j, j₀ ≤ j → 3 * wordLen (size j) ≤ 2 ^ ex j
  wordWt_pos : ∀ ℓ, 0 < wordWt ℓ
  wordWt_le_one : ∀ ℓ, wordWt ℓ ≤ 1

namespace WordFamily

/-- The distances of the bridges of index `j`. -/
def dist (F : WordFamily) (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ F.ex j) (2 ^ (F.ex j + 1))

/-- The interaction of a word family. -/
noncomputable def toW (F : WordFamily) : Interaction
  | 0 => 0
  | 1 => pauliZ 0
  | 2 => pauliZ 0 * pauliZ 1
  | ℓ + 3 => (F.wordWt (ℓ + 3) : ℂ) • ∑ j ∈ Finset.Icc F.j₀ (ℓ + 3), wordTerm (F.size j) (ℓ + 3) +
      (F.bridgeWt (ℓ + 3) : ℂ) •
        ∑ j ∈ Finset.Icc F.j₀ (ℓ + 3), bridgeTerm (F.size j) (F.dist j) (ℓ + 3)

/-- The bridge weights lie in `[0,1]`. -/
def BridgeLeOne (F : WordFamily) : Prop := ∀ ℓ, 0 ≤ F.bridgeWt ℓ ∧ F.bridgeWt ℓ ≤ 1

end WordFamily

/-- `12 m + 30 ≤ 2 ^ m` for `m ≥ 8`: three words fit into the shortest bridge distance (lines 1275-1277). -/
theorem three_wordLen_le_two_pow {m : ℕ} (hm : 8 ≤ m) : 3 * wordLen m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => unfold wordLen at *; rw [pow_succ]; omega

/-- Lines 1772-1774: `2 ^ j ≥ 3 (4 j² + 10)` for `j ≥ 12`, so in particular `2 ^ j > 4 j² + 10`. -/
theorem three_wordLen_sq_le_two_pow {j : ℕ} (hj : 12 ≤ j) :
    3 * wordLen (j ^ 2) ≤ 2 ^ j ∧ wordLen (j ^ 2) < 2 ^ j := by
  have h : 3 * wordLen (j ^ 2) ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => unfold wordLen at *; rw [pow_succ 2 j]; nlinarith
  exact ⟨h, by unfold wordLen at *; omega⟩

/-- Line 617: the sets `k_m + 𝒟_m` are pairwise disjoint. -/
theorem wordLen_add_dist_inj {m m' r r' : ℕ} (hr : r ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))
    (hr' : r' ∈ Finset.Ico (2 ^ m') (2 ^ (m' + 1))) (h : wordLen m + r = wordLen m' + r') : m = m' := by
  simp only [Finset.mem_Ico, wordLen] at *
  rcases lt_trichotomy m m' with hlt | rfl | hlt
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show m + 1 ≤ m' from hlt)
    omega
  · rfl
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show m' + 1 ≤ m from hlt)
    omega

/-- Lines 1773-1774: the sets `4 j² + 10 + [2 ^ j, 2 ^ (j + 1))` are pairwise disjoint. -/
theorem wordLen_sq_add_dist_inj {j j' r r' : ℕ} (hr : r ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)))
    (hr' : r' ∈ Finset.Ico (2 ^ j') (2 ^ (j' + 1)))
    (h : wordLen (j ^ 2) + r = wordLen (j' ^ 2) + r') : j = j' := by
  simp only [Finset.mem_Ico, wordLen] at *
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show j + 1 ≤ j' from hlt)
    have := Nat.pow_le_pow_left hlt.le 2
    omega
  · rfl
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show j' + 1 ≤ j from hlt)
    have := Nat.pow_le_pow_left hlt.le 2
    omega

/-- The family with all words `m ≥ 8`, distances `𝒟_m`, word weight one and bridge weight `b`. -/
noncomputable def allWords (b : ℕ → ℝ) : WordFamily where
  j₀ := 8
  size := id
  ex := id
  wordWt := fun _ => 1
  bridgeWt := b
  size_ge := fun _ h => h
  le_size := fun _ _ => le_rfl
  size_inj := fun _ _ _ _ h => h
  bridge_inj := fun _ _ _ _ _ _ hr hs h => wordLen_add_dist_inj hr hs h
  room := fun _ h => three_wordLen_le_two_pow h
  wordWt_pos := fun _ => one_pos
  wordWt_le_one := fun _ => le_rfl

/-- The data of `mainW lam`. -/
noncomputable def mainFamily (lam : ℝ) : WordFamily := allWords fun _ => lam

/-- The data of `agreeW R lam`. -/
noncomputable def agreeFamily (R : ℕ) (lam : ℝ) : WordFamily := allWords fun ℓ => if ℓ ≤ R then 0 else lam

/-- The data of `fastW lam`. -/
noncomputable def fastFamily (lam : ℝ) : WordFamily where
  j₀ := 12
  size := fun j => j ^ 2
  ex := id
  wordWt := fastWeight
  bridgeWt := fun ℓ => fastWeight ℓ * lam
  size_ge := fun j h => by nlinarith
  le_size := fun j _ => by nlinarith
  size_inj := fun i j _ _ h => (Nat.pow_left_injective two_ne_zero) h
  bridge_inj := fun _ _ _ _ _ _ hr hs h => wordLen_sq_add_dist_inj hr hs h
  room := fun _ h => (three_wordLen_sq_le_two_pow h).1
  wordWt_pos := fun _ => Real.exp_pos _
  wordWt_le_one := fun ℓ => by
    unfold fastWeight
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos _).le)

/-- `W(λ)` is the interaction of `mainFamily`, for every real `λ`. -/
theorem mainW_eq (lam : ℝ) : mainW lam = (mainFamily lam).toW := by
  funext ℓ
  match ℓ with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | ℓ + 3 =>
    simp only [mainW, WordFamily.toW, mainFamily, allWords, WordFamily.dist, bridgeDist, id,
      Finset.sum_add_distrib, Finset.smul_sum, Complex.ofReal_one, one_smul]

/-- `agreeW R λ` is the interaction of `agreeFamily`, for every `R` and every real `λ`. -/
theorem agreeW_eq (R : ℕ) (lam : ℝ) : agreeW R lam = (agreeFamily R lam).toW := by
  funext ℓ
  match ℓ with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | ℓ + 3 =>
    by_cases h : ℓ + 3 ≤ R <;>
      simp [agreeW, WordFamily.toW, agreeFamily, allWords, WordFamily.dist, bridgeDist, h,
        Finset.sum_add_distrib, Finset.smul_sum]

/-- `fastW λ` is the interaction of `fastFamily`, for every real `λ`. -/
theorem fastW_eq (lam : ℝ) : fastW lam = (fastFamily lam).toW := by
  funext ℓ
  match ℓ with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | ℓ + 3 =>
    simp only [fastW, WordFamily.toW, fastFamily, WordFamily.dist, id, Finset.sum_add_distrib,
      Finset.smul_sum, smul_add, smul_smul, Complex.ofReal_mul]

/-- The bridge weights of `W(λ)` lie in `[0,1]` for `0 ≤ λ ≤ 1`. -/
theorem mainFamily_bridgeLeOne {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (mainFamily lam).BridgeLeOne := fun _ => ⟨h0, h1⟩

/-- The bridge weights of `agreeW R λ` lie in `[0,1]` for `0 ≤ λ ≤ 1`. -/
theorem agreeFamily_bridgeLeOne (R : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (agreeFamily R lam).BridgeLeOne := fun ℓ => by
  change 0 ≤ (if ℓ ≤ R then 0 else lam) ∧ (if ℓ ≤ R then 0 else lam) ≤ 1
  split <;> simp [h0, h1]

/-- The bridge weights of `fastW λ` lie in `[0,1]` for `0 ≤ λ ≤ 1`. -/
theorem fastFamily_bridgeLeOne {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (fastFamily lam).BridgeLeOne := fun ℓ =>
  ⟨mul_nonneg ((fastFamily lam).wordWt_pos ℓ).le h0,
    (mul_le_of_le_one_left h0 ((fastFamily lam).wordWt_le_one ℓ)).trans h1⟩

end SpinCorrelations

end
