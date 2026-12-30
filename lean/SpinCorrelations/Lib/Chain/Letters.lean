module

public import SpinCorrelations.Lib.Chain.Glue
public import SpinCorrelations.Definitions

/-!
# The letters of a word, and nonoverlap (lines 572-594)
-/

@[expose] public section

namespace SpinCorrelations

/-- The letter with index `i` of the word `w_m(s)`, in closed form; `t j` is the sign `s_{j+1}`. -/
def letter (m : ℕ) (t : ℕ → Bool) (i : ℕ) : Bool :=
  if i < 4 then true else if i = 4 then false else if 4 * m + 5 < i then false else
    if i = 4 * m + 5 then true else
      if i % 4 = 1 then t ((i - 5) / 4) else if i % 4 = 2 then !t ((i - 5) / 4) else decide (i % 4 = 3)

/-- A sign vector as a function on the natural numbers. -/
def signFun {m : ℕ} (s : SignVec m) (j : ℕ) : Bool := if h : j < m then s ⟨j, h⟩ else true

theorem flatMap_getElem? (L : List Bool) (E : List Bool) : ∀ (i r : ℕ) (hi : i < L.length), r < 4 →
    (L.flatMap (fun b => [b, !b, true, false]) ++ E)[4 * i + r]? =
      some (if r = 0 then L[i] else if r = 1 then !L[i] else decide (r = 2)) := by
  induction L with
  | nil => intro i r hi; simp at hi
  | cons b L ih =>
    intro i r hi hr
    cases i with
    | zero => interval_cases r <;> simp
    | succ i =>
      have := ih i r (by simpa using hi) hr
      have e : 4 * (i + 1) + r = 4 * i + r + 4 := by ring
      rw [e]
      simpa using this

theorem flatMap_length (L : List Bool) :
    (L.flatMap (fun b => [b, !b, true, false])).length = 4 * L.length := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring

/-- The letters of a word in closed form (lines 572-578). -/
theorem word_eq_letter {m : ℕ} (s : SignVec m) (i : Fin (wordLen m)) :
    word s i = letter m (signFun s) i := by
  obtain ⟨i, hi⟩ := i
  have hlen : wordLen m = 4 * m + 10 := rfl
  have key : (wordList s)[i]? = some (letter m (signFun s) i) := by
    have hL : ((List.ofFn s).flatMap (fun b => [b, !b, true, false])).length = 4 * m := by
      rw [flatMap_length, List.length_ofFn]
    unfold wordList
    rw [List.append_assoc]
    by_cases h5 : i < 5
    · interval_cases i <;> simp [letter]
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 5 := ⟨i - 5, by omega⟩
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.add_sub_cancel]
      by_cases h4 : i < 4 * m
      · have hj : i / 4 < (List.ofFn s).length := by simp; omega
        have := flatMap_getElem? (List.ofFn s) [true, false, false, false, false] (i / 4) (i % 4) hj
          (Nat.mod_lt _ (by norm_num))
        rw [Nat.div_add_mod] at this
        rw [this]
        have hs : signFun s (i / 4) = s ⟨i / 4, by simpa using hj⟩ := by
          unfold signFun; rw [dite_eq_left]
        have h1 : ¬ i + 5 < 4 := by omega
        have h2 : ¬ i + 5 = 4 := by omega
        have h3 : ¬ 4 * m + 5 < i + 5 := by omega
        have h6 : ¬ i + 5 = 4 * m + 5 := by omega
        have h7 : (i + 5 - 5) / 4 = i / 4 := by simp
        simp only [letter, h1, h2, h3, h6, ite_false, h7, hs, List.getElem_ofFn]
        have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
        have e : (i + 5) % 4 = (i % 4 + 1) % 4 := by omega
        rw [e]
        generalize i % 4 = r at hr
        interval_cases r <;> simp
      · rw [List.getElem?_append_right (by rw [hL]; omega), hL]
        obtain ⟨r, rfl⟩ : ∃ r, i = 4 * m + r := ⟨i - 4 * m, by omega⟩
        have hr : r < 5 := by omega
        rw [Nat.add_sub_cancel_left]
        interval_cases r <;> simp [letter]
  have h2 : (wordList s)[i]? = some (word s ⟨i, hi⟩) := by
    unfold word
    rw [List.getElem?_eq_getElem (by rw [wordList_length]; exact hi)]
    rfl
  rw [key] at h2
  exact (Option.some.inj h2).symm

/-- The word determines the sign vector. -/
theorem word_injective {m : ℕ} : Function.Injective (word (m := m)) := by
  intro s s' h
  funext j
  have h1 := congrFun h ⟨5 + 4 * j, by unfold wordLen; omega⟩
  rw [word_eq_letter, word_eq_letter] at h1
  have e : ∀ t : SignVec m, letter m (signFun t) (5 + 4 * j) = t j := by
    intro t
    have hj := j.2
    have h5 : (5 + 4 * (j : ℕ)) % 4 = 1 := by omega
    have h6 : (5 + 4 * (j : ℕ) - 5) / 4 = j := by omega
    simp only [letter, h5, h6, ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [signFun]
  simpa only [e] using h1

section Runs

variable {m : ℕ} {t : ℕ → Bool} {i : ℕ}

theorem letter_first (h : i < 4) : letter m t i = true := by simp [letter, h]

theorem letter_last (h : 4 * m + 6 ≤ i) : letter m t i = false := by
  unfold letter
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem letter_zero_mod (h : i % 4 = 0) (h4 : 4 ≤ i) : letter m t i = false := by
  unfold letter
  split_ifs <;> first | rfl | omega | (simp; omega)

theorem letter_three_mod (h : i % 4 = 3) (h4 : i ≤ 4 * m + 5) : letter m t i = true := by
  unfold letter
  split_ifs <;> first | rfl | omega | (simp; omega)

theorem letter_penultimate : letter m t (4 * m + 5) = true := by
  unfold letter
  split_ifs <;> first | rfl | omega

/-- Lines 587-589: the only run of four pluses in a word is the initial one. -/
theorem letter_plus_run (h : ∀ r < 4, letter m t (i + r) = true) : i = 0 := by
  by_contra h0
  have h1 := h ((4 - i % 4) % 4) (Nat.mod_lt _ (by norm_num))
  rw [letter_zero_mod (by omega) (by omega)] at h1
  exact absurd h1 (by simp)

/-- Lines 587-589: the only run of four minuses in a word is the terminal one. -/
theorem letter_minus_run (hi : i + 4 ≤ wordLen m) (h : ∀ r < 4, letter m t (i + r) = false) :
    i + 4 = wordLen m := by
  unfold wordLen at *
  by_contra h0
  by_cases h5 : 4 * m + 2 ≤ i
  · have h1 := h (4 * m + 5 - i) (by omega)
    rw [show i + (4 * m + 5 - i) = 4 * m + 5 by omega, letter_penultimate] at h1
    exact absurd h1 (by simp)
  · have h1 := h (3 - i % 4) (by omega)
    rw [letter_three_mod (by omega) (by omega)] at h1
    exact absurd h1 (by simp)

end Runs

theorem HasWord.letter {n m a : ℕ} {h : a + wordLen m ≤ n} {σ : Config n} (hw : HasWord m a h σ) :
    ∃ t, ∀ i (hi : i < wordLen m), σ ⟨a + i, by omega⟩ = letter m t i := by
  obtain ⟨s, hs⟩ := hw
  refine ⟨signFun s, fun i hi => ?_⟩
  rw [← word_eq_letter s ⟨i, hi⟩, ← hs]
  rfl

/-- Lines 589-594: two words of any lengths in one configuration, on blocks with a common site, are on
the same block. -/
theorem HasWord.unique {n m a m' a' : ℕ} {h : a + wordLen m ≤ n} {h' : a' + wordLen m' ≤ n}
    {σ : Config n} (hw : HasWord m a h σ) (hw' : HasWord m' a' h' σ)
    (hd : ¬Disjoint (block n a (wordLen m)) (block n a' (wordLen m'))) : m = m' ∧ a = a' := by
  wlog hle : a ≤ a' generalizing m a m' a'
  · have := this hw' hw (fun hd' => hd hd'.symm) (by omega)
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨t, ht⟩ := hw.letter
  obtain ⟨t', ht'⟩ := hw'.letter
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 hd
  rw [mem_block] at hx hx'
  have hk : wordLen m = 4 * m + 10 := rfl
  have hk' : wordLen m' = 4 * m' + 10 := rfl
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hc0 : c = 0 := by
    by_contra hc
    by_cases h4 : c + 4 ≤ wordLen m
    · refine hc (letter_plus_run (m := m) (t := t) fun r hr => ?_)
      rw [← ht (c + r) (by omega), ← letter_first (m := m') (t := t') hr, ← ht' r (by omega)]
      congr 1
      apply Fin.ext
      simp only
      omega
    · have h1 := ht c (by omega)
      have h2 := ht' 0 (by omega)
      rw [letter_first (by norm_num)] at h2
      rw [letter_last (by omega)] at h1
      simp only [Nat.add_zero] at h2
      rw [h1] at h2
      exact absurd h2 (by simp)
  subst hc0
  refine ⟨?_, rfl⟩
  simp only [Nat.add_zero] at ht'
  rcases lt_trichotomy m m' with hlt | heq | hlt
  · have := letter_minus_run (m := m') (t := t') (i := 4 * m + 6) (by omega) fun r hr => by
      rw [← ht' _ (by omega), ht _ (by omega), letter_last (by omega)]
    omega
  · exact heq
  · have := letter_minus_run (m := m) (t := t) (i := 4 * m' + 6) (by omega) fun r hr => by
      rw [← ht _ (by omega), ht' _ (by omega), letter_last (by omega)]
    omega

/-- Lines 583-585: every word has magnetization zero; its variable spins are the adjacent opposite pairs
`(s_j, -s_j)` at the offsets `5 + 4 j`, `6 + 4 j`. -/
theorem magnetization_word {m : ℕ} (s : SignVec m) :
    magnetization (word s) = 0 ∧ ∀ j : Fin m,
      word s ⟨5 + 4 * j, by unfold wordLen; omega⟩ = s j ∧
        word s ⟨6 + 4 * j, by unfold wordLen; omega⟩ = !s j := by
  refine ⟨?_, fun j => ?_⟩
  · have h1 : magnetization (word s) = ((wordList s).map spin).sum := by
      unfold magnetization word
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [wordList_length]) fun i h1 h2 => ?_
      simp
    have h2 : ∀ L : List Bool, ((L.flatMap (fun b => [b, !b, true, false])).map spin).sum = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons b L ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; cases b <;> rfl
    rw [h1, wordList, List.map_append, List.map_append, List.sum_append, List.sum_append, h2]
    rfl
  · have hj := j.2
    constructor
    · rw [word_eq_letter]
      have h5 : (5 + 4 * (j : ℕ)) % 4 = 1 := by omega
      have h6 : (5 + 4 * (j : ℕ) - 5) / 4 = j := by omega
      simp only [letter, h5, h6, ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [signFun]
    · rw [word_eq_letter]
      have h5 : (6 + 4 * (j : ℕ)) % 4 = 2 := by omega
      have h6 : (6 + 4 * (j : ℕ) - 5) / 4 = j := by omega
      simp only [letter, h5, h6, ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [signFun]

end SpinCorrelations

end
