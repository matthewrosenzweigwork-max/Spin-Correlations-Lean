module

public import SpinCorrelations.Lib.Chain.WellFormed

/-!
# At the length of a word the interaction acts on every site (lines 66-67, 198, 1839-1840)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

/-- `V ≠ 0`: some matrix entry between two words is not zero. -/
theorem exists_opV_ne_zero {m : ℕ} (hm : 2 ≤ m) : ∃ s s', opV m s s' ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : opV m = 0 := by ext s s'; exact hc s s'
  have h1 : (1 : ℕ) < 2 ^ (m - 1) := Nat.one_lt_two_pow (by omega)
  have h2 := opV_mulVec_qVec (m := m) (by omega) le_rfl h1
  rw [h0, zero_mulVec] at h2
  have h3 := braket_pVec_pVec (m := m) (by omega) (i := 1 + 1) (j := 1 + 1) ⟨by omega, h1⟩ ⟨by omega, h1⟩
  rw [← h2, ite_eq_left rfl] at h3
  simp [braket] at h3

variable {m : ℕ}

/-- Two words of the same length do not differ at exactly one site. -/
theorem word_ne_of_flip {σ σ' : Config (wordLen m)} {h : 0 + wordLen m ≤ wordLen m} (hw : HasWord m 0 h σ)
    {x : Fin (wordLen m)} (hx : σ' x ≠ σ x) (ho : ∀ y, y ≠ x → σ' y = σ y) : ¬HasWord m 0 h σ' := by
  intro hw'
  have hwin : ∀ ρ : Config (wordLen m), window 0 h ρ = ρ := fun ρ => funext fun i => congrArg ρ (Fin.ext (by simp))
  obtain ⟨s, hs⟩ := hw
  obtain ⟨s', hs'⟩ := hw'
  rw [hwin] at hs hs'
  have h1 := (magnetization_word s).1
  have h2 := (magnetization_word s').1
  rw [← hs] at h1
  rw [← hs'] at h2
  unfold magnetization at h1 h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1 h2
  rw [Finset.sum_congr rfl fun y hy => by rw [ho y (Finset.ne_of_mem_erase hy)]] at h2
  have h3 : spin (σ' x) = spin (σ x) := by linarith
  refine hx ?_
  revert h3
  cases σ' x <;> cases σ x <;> simp [spin]

/-- If one letter of a word on the whole interval is changed, then there are not two shorter words at the ends of the interval: this
would need a run of four minuses and a run of four pluses inside the word. -/
theorem not_two_words_of_flip {m' r : ℕ} (hm' : 8 ≤ m') (hr : 3 * wordLen m' ≤ r) (hl : wordLen m = wordLen m' + r)
    {σ σ' : Config (wordLen m)} {h : 0 + wordLen m ≤ wordLen m} (hw : HasWord m 0 h σ) {x : Fin (wordLen m)}
    (ho : ∀ y, y ≠ x → σ' y = σ y) {h1 : 0 + wordLen m' ≤ wordLen m} {h2 : r + wordLen m' ≤ wordLen m}
    (hw1 : HasWord m' 0 h1 σ') (hw2 : HasWord m' r h2 σ') : False := by
  have hk : wordLen m = 4 * m + 10 := rfl
  have hk' : wordLen m' = 4 * m' + 10 := rfl
  obtain ⟨t, ht⟩ := hw.letter
  obtain ⟨t1, ht1⟩ := hw1.letter
  obtain ⟨t2, ht2⟩ := hw2.letter
  -- a minus where the long word has a plus
  have e1 : x = ⟨0 + (4 * m' + 7), by omega⟩ := by
    by_contra hne
    have h3 := ho ⟨0 + (4 * m' + 7), by omega⟩ fun h => hne h.symm
    have h4 := ht1 (4 * m' + 7) (by omega)
    have h5 := ht (4 * m' + 7) (by omega)
    rw [letter_last (by omega)] at h4
    rw [letter_three_mod (by omega) (by omega)] at h5
    rw [h4, h5] at h3
    exact absurd h3 (by simp)
  -- a plus where the long word has a minus
  have e2 : ∃ i < 4, (x : ℕ) = r + i := by
    refine ⟨(4 - r % 4) % 4, by omega, ?_⟩
    by_contra hne
    have h3 := ho ⟨r + (4 - r % 4) % 4, by omega⟩ fun h => hne (congrArg Fin.val h).symm
    have h4 := ht2 ((4 - r % 4) % 4) (by omega)
    have h5 := ht (r + (4 - r % 4) % 4) (by omega)
    simp only [Nat.zero_add] at h5
    rw [letter_zero_mod (by omega) (by omega)] at h5
    rw [letter_first (by omega)] at h4
    rw [h4, h5] at h3
    exact absurd h3 (by simp)
  obtain ⟨i, hi, e2⟩ := e2
  have := congrArg Fin.val e1
  simp only at this
  omega

/-- Lines 66-67 and 198, for every word family and every bridge weight: at the length `k_m` of a word the interaction acts on
all sites. If it were supported in `S` and `x ∉ S`, an entry `⟨w_m(s), V w_m(s')⟩ ≠ 0` would not change when the spin at `x` is reversed in both
arguments. But then the arguments are not words any more, and they do not carry two words at the ends of the interval. -/
theorem WordFamily.supportedIn_eq_univ (F : WordFamily) {j : ℕ} (hj : F.j₀ ≤ j)
    {S : Finset (Fin (wordLen (F.size j)))} (hS : SupportedIn S (F.toW (wordLen (F.size j)))) : S = Finset.univ := by
  have hm := F.size_ge j hj
  have hwin : ∀ ρ : Config (wordLen (F.size j)), window 0 (by omega) ρ = ρ :=
    fun ρ => funext fun i => congrArg ρ (Fin.ext (by simp))
  have h42 := F.wordLen_size_ge hj
  have hcl : clW (wordLen (F.size j)) = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, wordLen (F.size j) = k + 3 := ⟨wordLen (F.size j) - 3, by omega⟩
    rw [hk]; rfl
  have hentry : ∀ σ τ, F.toW (wordLen (F.size j)) σ τ =
      (F.wordWt (wordLen (F.size j)) : ℂ) * wordAt _ (F.size j) 0 (by omega) (opV (F.size j)) σ τ +
        (F.bridgeWt (wordLen (F.size j)) : ℂ) * F.bridgeSum (wordLen (F.size j)) σ τ := by
    intro σ τ
    have hws : F.wordSum (wordLen (F.size j)) = wordAt _ (F.size j) 0 (by omega) (opV (F.size j)) := by
      rw [F.wordSum_eq hj rfl, wordTerm, dite_eq_left rfl]
      rfl
    rw [F.toW_eq, hcl, zero_add, hws, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hbr : ∀ σ τ, F.bridgeSum (wordLen (F.size j)) σ τ ≠ 0 →
      ∃ (m' r : ℕ) (_ : 8 ≤ m') (_ : 3 * wordLen m' ≤ r) (_ : wordLen (F.size j) = wordLen m' + r)
        (h1 : 0 + wordLen m' ≤ wordLen (F.size j)) (h2 : r + wordLen m' ≤ wordLen (F.size j)),
        HasWord m' 0 h1 σ ∧ HasWord m' r h2 σ := by
    intro σ τ h0
    rcases F.bridgeSum_cases (wordLen (F.size j)) with h | ⟨i, r, hi, hr, hl, h⟩
    · rw [h] at h0; exact absurd rfl h0
    · rw [h] at h0
      obtain ⟨h1, h2, -⟩ := bridgeAt_ne_zero h0
      refine ⟨F.size i, r, F.size_ge i hi, F.dist_ge hi hr, hl, by omega, by omega, h1, ?_⟩
      simpa only [Nat.zero_add] using h2
  obtain ⟨s, s', hss⟩ := exists_opV_ne_zero (m := F.size j) (by omega)
  have hσ : HasWord (F.size j) 0 (by omega) (word s) := ⟨s, hwin _⟩
  have h1 : F.toW (wordLen (F.size j)) (word s) (word s') ≠ 0 := by
    have hb : F.bridgeSum (wordLen (F.size j)) (word s) (word s') = 0 := by
      by_contra hc
      obtain ⟨m', r, h8, hr, hl, h1, h2, hw1, hw2⟩ := hbr _ _ hc
      have := (hσ.unique hw1 (Finset.not_disjoint_iff.2 ⟨⟨0, by omega⟩, by rw [mem_block]; simp only; omega, by
        rw [mem_block]; simp only; unfold wordLen; omega⟩)).1
      have h43 : wordLen m' = 4 * m' + 10 := rfl
      rw [this] at hl
      omega
    rw [hentry, hb, mul_zero, add_zero,
      wordAt_apply_word (fun x hx => absurd (by rw [mem_block]; omega) hx) (hwin (word s)) (hwin (word s'))]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (F.wordWt_pos _).ne') hss
  by_contra hSu
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra hc
    push Not at hc
    exact hSu (Finset.eq_univ_iff_forall.2 hc)
  have hag : ∀ y ∉ S, word s y = word s' y := by
    intro y hy
    by_contra hc
    exact h1 (hS.apply_eq_zero hy hc)
  let σ' : Config (wordLen (F.size j)) := Function.update (word s) x (!word s x)
  let τ' : Config (wordLen (F.size j)) := Function.update (word s') x (!word s' x)
  have h2 : F.toW (wordLen (F.size j)) (word s) (word s') = F.toW (wordLen (F.size j)) σ' τ' := by
    refine hS.apply_congr hag (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
    · by_cases hyx : y = x
      · subst hyx
        simp only [σ', τ', Function.update_self, hag y hy]
      · simp only [σ', τ', Function.update_of_ne hyx, hag y hy]
    · exact (Function.update_of_ne (fun h : y = x => hx (h ▸ hy)) _ _).symm
    · exact (Function.update_of_ne (fun h : y = x => hx (h ▸ hy)) _ _).symm
  have hflip : σ' x ≠ word s x := by
    simp only [σ', Function.update_self]
    cases word s x <;> simp
  have hoff : ∀ y, y ≠ x → σ' y = word s y := fun y hy => Function.update_of_ne hy _ _
  have h3 : wordAt _ (F.size j) 0 (by omega) (opV (F.size j)) σ' τ' = 0 := by
    by_contra hc
    exact word_ne_of_flip hσ hflip hoff (wordAt_ne_zero hc).1
  have h4 : F.bridgeSum (wordLen (F.size j)) σ' τ' = 0 := by
    by_contra hc
    obtain ⟨m', r, h8, hr, hl, h1, h2, hw1, hw2⟩ := hbr _ _ hc
    exact not_two_words_of_flip h8 hr hl hσ hoff hw1 hw2
  rw [h2, hentry, h3, h4, mul_zero, mul_zero, add_zero] at h1
  exact h1 rfl

/-- The interactions of a word family have unbounded range. -/
theorem WordFamily.unbounded_range (F : WordFamily) (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ∀ S : Finset (Fin ℓ), SupportedIn S (F.toW ℓ) → S = Finset.univ := by
  refine ⟨wordLen (F.size (max F.j₀ N)), ?_, fun S hS => F.supportedIn_eq_univ (le_max_left _ _) hS⟩
  have h1 := F.le_size (max F.j₀ N) (le_max_left _ _)
  have h2 := le_max_right F.j₀ N
  unfold wordLen
  omega

end SpinCorrelations

end
