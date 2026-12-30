module

public import SpinCorrelations.Lib.Chain.WordCount
public import SpinCorrelations.Lib.Chain.Magnet
public import SpinCorrelations.Lib.Chain.TwoSplit

/-!
# The dimension of `𝓕_T`, in the full space and in the neutral sector (lines 1286-1315)
-/

@[expose] public section

namespace SpinCorrelations

theorem card_block {n a ℓ : ℕ} (h : a + ℓ ≤ n) : (block n a ℓ).card = ℓ := by
  conv_rhs => rw [← Fintype.card_fin ℓ, ← Finset.card_univ]
  symm
  refine Finset.card_bij (s := (Finset.univ : Finset (Fin ℓ))) (fun i _ => (⟨a + i, by omega⟩ : Fin n)) (fun i _ => ?_) (fun i _ j _ hij => ?_) fun x hx => ?_
  · rw [mem_block]; simp only; omega
  · have := congrArg Fin.val hij
    exact Fin.ext (by simp only at this; omega)
  · rw [mem_block] at hx
    exact ⟨⟨x - a, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩

theorem card_twoBlocks {n m a b : ℕ} (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n)
    (hab : Disjoint (block n a (wordLen m)) (block n b (wordLen m))) :
    (twoBlocks n m a b).card = 2 * wordLen m := by
  rw [twoBlocks, Finset.card_union_of_disjoint hab, card_block ha, card_block hb, two_mul]

theorem card_off_twoBlocks {n m a b : ℕ} (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n)
    (hab : Disjoint (block n a (wordLen m)) (block n b (wordLen m))) :
    Fintype.card {x : Fin n // x ∉ twoBlocks n m a b} = n - 2 * wordLen m := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, card_twoBlocks ha hb hab]

/-- The sites of a block that misses the two selected ones, as sites of the rest. -/
def blockInRest {n m a b c : ℕ} (hc : c + wordLen m ≤ n) (hd : Disjoint (block n c (wordLen m)) (twoBlocks n m a b)) :
    Fin (wordLen m) ↪ {x : Fin n // x ∉ twoBlocks n m a b} where
  toFun i := ⟨⟨c + i, by omega⟩, Finset.disjoint_left.1 hd (by rw [mem_block]; simp only; omega)⟩
  inj' i j hij := by
    have := congrArg (fun x : {x : Fin n // x ∉ twoBlocks n m a b} => (x.1 : ℕ)) hij
    exact Fin.ext (by simp only at this; omega)

theorem hasWord_rest_iff {n m a b c : ℕ} (hc : c + wordLen m ≤ n)
    (hd : Disjoint (block n c (wordLen m)) (twoBlocks n m a b)) (ρ : RestConfig (twoBlocks n m a b)) :
    HasWord m c hc (glue _ (fun _ => false) ρ) ↔ ∃ s, (fun i => ρ (blockInRest hc hd i)) = word s := by
  have h : window c hc (glue _ (fun _ => false) ρ) = fun i => ρ (blockInRest hc hd i) := by
    funext i
    exact dite_eq_right (blockInRest hc hd i).2
  unfold HasWord
  rw [h]

namespace WordFamily

variable (F : WordFamily)

open Classical in
/-- `T`, lines 1286-1289: the numbers of sites to the left of the word intervals that miss the two selected ones and start at a
bridge distance from one of them. -/
noncomputable def excluded (n j a b : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun c =>
  c + wordLen (F.size j) ≤ n ∧ Disjoint (block n c (wordLen (F.size j))) (twoBlocks n (F.size j) a b) ∧
    ∃ r ∈ F.dist j, c + r = a ∨ a + r = c ∨ c + r = b ∨ b + r = c

/-- Lines 1286-1290: `|T| ≤ 4 · 2 ^ m` (for the general family `4 · 2 ^ ex j`): every start in `T` is a selected start plus
or minus a bridge distance, of which there are `2 ^ ex j`. -/
theorem card_excluded_le (n j a b : ℕ) : (F.excluded n j a b).card ≤ 4 * 2 ^ F.ex j := by
  classical
  have hsub : F.excluded n j a b ⊆ (F.dist j).biUnion fun r => {a - r, a + r, b - r, b + r} := by
    intro c hc
    obtain ⟨-, -, -, r, hr, h⟩ := Finset.mem_filter.1 hc
    refine Finset.mem_biUnion.2 ⟨r, hr, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ 4 fun r _ => Finset.card_le_four).trans ?_)
  have : (F.dist j).card = 2 ^ F.ex j := by
    rw [dist, Nat.card_Ico, pow_succ]; omega
  rw [this, mul_comm]

open Classical in
/-- The union bound over `T`, for the rest configurations with a property `p`. -/
theorem card_le_card_freeRest_add {n j a b : ℕ} (p : RestConfig (twoBlocks n (F.size j) a b) → Prop) {M : ℕ}
    (hM : ∀ (c : ℕ) (hc : c + wordLen (F.size j) ≤ n)
      (hd : Disjoint (block n c (wordLen (F.size j))) (twoBlocks n (F.size j) a b)),
      Nat.card {ρ : RestConfig (twoBlocks n (F.size j) a b) //
        (∃ s, (fun i => ρ (blockInRest hc hd i)) = word s) ∧ p ρ} ≤ M) :
    Nat.card {ρ : RestConfig (twoBlocks n (F.size j) a b) // p ρ} ≤
      Nat.card {ρ : F.FreeRest n j a b // p ρ.1} + 4 * 2 ^ F.ex j * M := by
  let free : RestConfig (twoBlocks n (F.size j) a b) → Prop := fun ρ =>
    ∀ (c : ℕ) (hc : c + wordLen (F.size j) ≤ n),
      Disjoint (block n c (wordLen (F.size j))) (twoBlocks n (F.size j) a b) →
      (∃ r ∈ F.dist j, c + r = a ∨ a + r = c ∨ c + r = b ∨ b + r = c) →
      ¬HasWord (F.size j) c hc (glue _ (fun _ => false) ρ)
  have h1 : Nat.card {ρ : F.FreeRest n j a b // p ρ.1} =
      (Finset.univ.filter fun ρ : RestConfig (twoBlocks n (F.size j) a b) => p ρ ∧ free ρ).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter free p).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let bad : ℕ → Finset (RestConfig (twoBlocks n (F.size j) a b)) := fun c => Finset.univ.filter fun ρ =>
    ∃ (hc : c + wordLen (F.size j) ≤ n), Disjoint (block n c (wordLen (F.size j))) (twoBlocks n (F.size j) a b) ∧
      HasWord (F.size j) c hc (glue _ (fun _ => false) ρ) ∧ p ρ
  have hsub : (Finset.univ.filter fun ρ => p ρ) ⊆
      (Finset.univ.filter fun ρ => p ρ ∧ free ρ) ∪ (F.excluded n j a b).biUnion bad := by
    intro ρ hρ
    have hp := (Finset.mem_filter.1 hρ).2
    by_cases hf : free ρ
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp, hf⟩)
    · simp only [free] at hf
      push Not at hf
      obtain ⟨c, hc, hd, hr, hw⟩ := hf
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨?_, hc, hd, hr⟩, ?_⟩)
      · exact Finset.mem_range.2 (by omega)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, hd, hw, hp⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (Finset.card_biUnion_le_card_mul _ _ M fun c hc => ?_).trans (Nat.mul_le_mul_right M (F.card_excluded_le n j a b))
  obtain ⟨-, hc, hd, -⟩ := Finset.mem_filter.1 hc
  refine le_trans (le_of_eq ?_) (hM c hc hd)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg _ (Finset.filter_congr fun ρ _ => ?_)
  rw [← hasWord_rest_iff hc hd]
  exact ⟨fun ⟨_, _, h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨hc, hd, h, h'⟩⟩

section Selected

variable {j n a r : ℕ}

theorem disjoint_selected (hj : F.j₀ ≤ j) (hr : r ∈ F.dist j) :
    Disjoint (block n a (wordLen (F.size j))) (block n (a + r) (wordLen (F.size j))) :=
  block_disjoint_of_le (by have := F.dist_ge hj hr; omega)

/-- Lines 1296-1300, for every word family with `ex j ≤ size j`: with `N = n - 2k` remaining spins
`dim 𝓕_T ≥ 2^N - ∑_{I ∈ T} rank P_I ≥ (1 - 2^(-2m-8)) 2^N ≥ 2^(N-1)`. -/
theorem card_freeRest_ge (hj : F.j₀ ≤ j) (hex : F.ex j ≤ F.size j) (hr : r ∈ F.dist j)
    (hF : a + (wordLen (F.size j) + r) ≤ n) :
    (1 - (1 / 2 : ℝ) ^ (2 * F.size j + 8)) * 2 ^ (n - 2 * wordLen (F.size j)) ≤
        Fintype.card (F.FreeRest n j a (a + r)) ∧
      2 ^ (n - 2 * wordLen (F.size j)) ≤ 2 * Fintype.card (F.FreeRest n j a (a + r)) := by
  classical
  set k := wordLen (F.size j) with hk
  have hr3 : 3 * k ≤ r := F.dist_ge hj hr
  have hN := card_off_twoBlocks (n := n) (m := F.size j) (a := a) (b := a + r) (by omega) (by omega)
    (F.disjoint_selected hj hr)
  have h := F.card_le_card_freeRest_add (n := n) (j := j) (a := a) (b := a + r) (fun _ => True)
    (M := 2 ^ F.size j * 2 ^ (n - 2 * k - k)) fun c hc hd => by
      have := card_word_config (blockInRest hc hd)
      rw [hN] at this
      rw [← this, ← Nat.card_eq_fintype_card]
      exact le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_left trivial))
  have e1 : Nat.card {ρ : RestConfig (twoBlocks n (F.size j) a (a + r)) // True} = 2 ^ (n - 2 * k) := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_eq_fintype_card, Fintype.card_fun, hN, Fintype.card_bool]
  have e2 : Nat.card {ρ : F.FreeRest n j a (a + r) // True} = Fintype.card (F.FreeRest n j a (a + r)) :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)).trans Nat.card_eq_fintype_card
  rw [e1, e2] at h
  have hkN : k ≤ n - 2 * k := by omega
  have hpow : 4 * 2 ^ F.ex j * (2 ^ F.size j * 2 ^ (n - 2 * k - k)) * 2 ^ (2 * F.size j + 8) ≤ 2 ^ (n - 2 * k) := by
    calc _ = 2 ^ (2 + F.ex j + (F.size j + (n - 2 * k - k)) + (2 * F.size j + 8)) := by
          rw [show (4 : ℕ) = 2 ^ 2 from rfl]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [hk] at hkN ⊢; unfold wordLen at *; omega)
  have h1 : (1 - (1 / 2 : ℝ) ^ (2 * F.size j + 8)) * 2 ^ (n - 2 * k) ≤ Fintype.card (F.FreeRest n j a (a + r)) := by
    have h' : (2 : ℝ) ^ (n - 2 * k) ≤ Fintype.card (F.FreeRest n j a (a + r)) +
        4 * 2 ^ F.ex j * (2 ^ F.size j * 2 ^ (n - 2 * k - k)) := by exact_mod_cast h
    have hpow' : (4 : ℝ) * 2 ^ F.ex j * (2 ^ F.size j * 2 ^ (n - 2 * k - k)) * 2 ^ (2 * F.size j + 8) ≤
        2 ^ (n - 2 * k) := by exact_mod_cast hpow
    have h2 : (4 : ℝ) * 2 ^ F.ex j * (2 ^ F.size j * 2 ^ (n - 2 * k - k)) ≤
        (1 / 2) ^ (2 * F.size j + 8) * 2 ^ (n - 2 * k) := by
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hpow'
    linarith
  refine ⟨h1, ?_⟩
  have h3 : (1 / 2 : ℝ) ^ (2 * F.size j + 8) ≤ 1 / 2 := by
    calc _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _
  have h4 : (0 : ℝ) < 2 ^ (n - 2 * k) := by positivity
  have h5 : (2 : ℝ) ^ (n - 2 * k) ≤ 2 * Fintype.card (F.FreeRest n j a (a + r)) := by nlinarith
  exact_mod_cast h5

/-- Lines 1313-1315, for every word family with `ex j ≤ size j`: since `N = n - 2k ≥ r - k ≥ 2k`, the intervals of `T`
remove at most the fraction `2^(-2m-7) ≤ 1/2` of the neutral configurations of the remaining spins. -/
theorem card_neutral_freeRest_ge (hj : F.j₀ ≤ j) (hex : F.ex j ≤ F.size j) (hr : r ∈ F.dist j)
    (hF : a + (wordLen (F.size j) + r) ≤ n) (hn : Even n) :
    (1 - (1 / 2 : ℝ) ^ (2 * F.size j + 7)) *
        ((n - 2 * wordLen (F.size j)).choose ((n - 2 * wordLen (F.size j)) / 2) : ℝ) ≤
        Nat.card {ρ : F.FreeRest n j a (a + r) // restMag ρ.1 = 0} ∧
      (n - 2 * wordLen (F.size j)).choose ((n - 2 * wordLen (F.size j)) / 2) ≤
        2 * Nat.card {ρ : F.FreeRest n j a (a + r) // restMag ρ.1 = 0} := by
  set k := wordLen (F.size j) with hk
  have hr3 : 3 * k ≤ r := F.dist_ge hj hr
  have hN := card_off_twoBlocks (n := n) (m := F.size j) (a := a) (b := a + r) (by omega) (by omega)
    (F.disjoint_selected hj hr)
  have hev : Even (n - 2 * k) := (Nat.even_sub (by omega)).2 (iff_of_true hn (even_two_mul k))
  have hkN : 2 * k ≤ n - 2 * k := by omega
  have h := F.card_le_card_freeRest_add (n := n) (j := j) (a := a) (b := a + r) (fun ρ => restMag ρ = 0)
    (M := 2 ^ F.size j * (n - 2 * k - k).choose ((n - 2 * k - k) / 2)) fun c hc hd => by
      have := card_neutral_word_config (blockInRest hc hd) (by rw [hN]; exact hev)
      rw [hN] at this
      rw [← this, ← Nat.card_eq_fintype_card]
      exact le_rfl
  have e1 : Nat.card {ρ : RestConfig (twoBlocks n (F.size j) a (a + r)) // restMag ρ = 0} =
      (n - 2 * k).choose ((n - 2 * k) / 2) := by
    have := card_neutral_fun {x : Fin n // x ∉ twoBlocks n (F.size j) a (a + r)} (by rw [hN]; exact hev)
    rw [hN] at this
    rw [← this, ← Nat.card_eq_fintype_card]
    rfl
  rw [e1] at h
  set B : ℝ := ((n - 2 * k).choose ((n - 2 * k) / 2) : ℝ) with hB
  set b : ℝ := ((n - 2 * k - k).choose ((n - 2 * k - k) / 2) : ℝ) with hb
  have hB0 : 0 < B := by rw [hB]; exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  obtain ⟨f1, f2⟩ := neutral_word_fraction (F.size j) hev hkN
  have h2 : 2 ^ F.size j * b ≤ 2 ^ F.size j / 2 ^ k * 2 * B := (div_le_iff₀ hB0).1 (f1.trans f2)
  have h' : B ≤ Nat.card {ρ : F.FreeRest n j a (a + r) // restMag ρ.1 = 0} +
      4 * 2 ^ F.ex j * (2 ^ F.size j * b) := by rw [hB, hb]; exact_mod_cast h
  have h3 : (4 : ℝ) * 2 ^ F.ex j * (2 ^ F.size j / 2 ^ k * 2) ≤ (1 / 2) ^ (2 * F.size j + 7) := by
    have hp : 4 * 2 ^ F.ex j * (2 ^ F.size j * 2) * 2 ^ (2 * F.size j + 7) ≤ 2 ^ k := by
      calc _ = 2 ^ (2 + F.ex j + (F.size j + 1) + (2 * F.size j + 7)) := by
            rw [show (4 : ℕ) = 2 ^ 2 from rfl]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [hk]; unfold wordLen; omega)
    have hp' : (4 : ℝ) * 2 ^ F.ex j * (2 ^ F.size j * 2) * 2 ^ (2 * F.size j + 7) ≤ 2 ^ k := by exact_mod_cast hp
    rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    calc (4 : ℝ) * 2 ^ F.ex j * (2 ^ F.size j / 2 ^ k * 2) * 2 ^ (2 * F.size j + 7) =
          4 * 2 ^ F.ex j * (2 ^ F.size j * 2) * 2 ^ (2 * F.size j + 7) / 2 ^ k := by ring
      _ ≤ 1 := (div_le_one hk0).2 hp'
  have h4 : 4 * 2 ^ F.ex j * (2 ^ F.size j * b) ≤ (1 / 2) ^ (2 * F.size j + 7) * B := by
    calc _ ≤ 4 * 2 ^ F.ex j * (2 ^ F.size j / 2 ^ k * 2 * B) := by gcongr
      _ = 4 * 2 ^ F.ex j * (2 ^ F.size j / 2 ^ k * 2) * B := by ring
      _ ≤ _ := by gcongr
  have h1 : (1 - (1 / 2 : ℝ) ^ (2 * F.size j + 7)) * B ≤
      Nat.card {ρ : F.FreeRest n j a (a + r) // restMag ρ.1 = 0} := by linarith
  refine ⟨h1, ?_⟩
  have h5 : (1 / 2 : ℝ) ^ (2 * F.size j + 7) ≤ 1 / 2 := by
    calc _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _
  have h6 : B ≤ 2 * Nat.card {ρ : F.FreeRest n j a (a + r) // restMag ρ.1 = 0} := by nlinarith
  rw [hB] at h6
  exact_mod_cast h6

end Selected

end WordFamily

/-- Lines 1275-1277: for `r ≥ 256` and `m = ⌊log₂ r⌋` we have `m ≥ 8` and `r ∈ 𝒟_m`; with `k = k_m` the word intervals
`I_L`, `I_R` that start at `a` and `a + r` (`a = x - 10` sites to the left of `x - 9`) are disjoint, since `r ≥ 2^m ≥ 3k > k`, and
their hull has length `k + r`. -/
theorem log_word_places {r : ℕ} (hr : 256 ≤ r) :
    8 ≤ Nat.log 2 r ∧ r ∈ bridgeDist (Nat.log 2 r) ∧ 3 * wordLen (Nat.log 2 r) ≤ 2 ^ Nat.log 2 r ∧
      2 ^ Nat.log 2 r ≤ r ∧ ∀ n a : ℕ,
        Disjoint (block n a (wordLen (Nat.log 2 r))) (block n (a + r) (wordLen (Nat.log 2 r))) ∧
          ∀ x : Fin n, x ∈ twoBlocks n (Nat.log 2 r) a (a + r) → x ∈ block n a (wordLen (Nat.log 2 r) + r) := by
  have h8 : 8 ≤ Nat.log 2 r := Nat.le_log_of_pow_le one_lt_two (by norm_num; exact hr)
  have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
  have h2 : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self one_lt_two r
  have h3 := three_wordLen_le_two_pow h8
  refine ⟨h8, Finset.mem_Ico.2 ⟨h1, h2⟩, h3, h1, fun n a => ⟨block_disjoint_of_le (by omega), fun x hx => ?_⟩⟩
  rw [mem_twoBlocks] at hx
  rw [mem_block]
  omega

end SpinCorrelations

end
