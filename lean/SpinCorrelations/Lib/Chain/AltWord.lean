module

public import SpinCorrelations.Lib.Chain.OneWord
public import SpinCorrelations.Lib.Chain.WellFormed

/-!
# A word in an alternating configuration (lines 1247-1255), for every word family
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

/-- The alternating configuration `((-1)^x)_x`, sites counted from one, outside `S`. -/
def altRest {n : ℕ} (S : Finset (Fin n)) : RestConfig S := fun x => decide ((x.1 : ℕ) % 2 = 1)

/-- The word `w_m(s)` on the block with `a` sites to its left, in the alternating configuration. -/
def altWord (n m a : ℕ) (s : SignVec m) : Config n := glueWord n m a (s, altRest _)

variable {n m a : ℕ}

theorem altWord_injective (h : a + wordLen m ≤ n) : Function.Injective (altWord n m a) := fun _ _ hs =>
  congrArg Prod.fst (glueWord_injective h hs)

theorem altWord_off (s : SignVec m) {x : Fin n} (hx : x ∉ block n a (wordLen m)) :
    altWord n m a s x = decide ((x : ℕ) % 2 = 1) := glueWord_of_notMem _ hx

theorem hasWord_altWord (h : a + wordLen m ≤ n) (s : SignVec m) : HasWord m a h (altWord n m a s) :=
  hasWord_glueWord h _

/-- Lines 1248-1250: in a word tensored with the alternating exterior the only word is the given one. -/
theorem altWord_only (h : a + wordLen m ≤ n) (s : SignVec m) {m' a' : ℕ} {h' : a' + wordLen m' ≤ n}
    (hw : HasWord m' a' h' (altWord n m a s)) : m' = m ∧ a' = a := by
  by_cases hd : Disjoint (block n a' (wordLen m')) (block n a (wordLen m))
  · have hk : wordLen m' = 4 * m' + 10 := rfl
    obtain ⟨t, ht⟩ := hw.letter
    have h1 : ∀ i (hi : i < 2), altWord n m a s ⟨a' + i, by omega⟩ = decide ((a' + i) % 2 = 1) := fun i hi =>
      altWord_off s (Finset.disjoint_left.1 hd (by rw [mem_block]; simp only; omega))
    have h2 := h1 0 (by norm_num)
    have h3 := h1 1 (by norm_num)
    rw [ht 0 (by omega), letter_first (by norm_num)] at h2
    rw [ht 1 (by omega), letter_first (by norm_num)] at h3
    have h4 := of_decide_eq_true h2.symm
    have h5 := of_decide_eq_true h3.symm
    omega
  · exact hw.unique (hasWord_altWord h s) hd

/-- Lines 1252-1255: for `n` even this configuration is neutral. -/
theorem magnetization_altWord (hn : Even n) (h : a + wordLen m ≤ n) (s : SignVec m) :
    magnetization (altWord n m a s) = 0 := by
  -- the alternating configuration on an interval of even length is neutral
  have hpair : ∀ b l : ℕ, ∑ i ∈ Finset.range (2 * l), spin (decide ((b + i) % 2 = 1)) = 0 := by
    intro b l
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · rw [show (b + 2 * l) % 2 = 0 by omega, show (b + (2 * l + 1)) % 2 = 1 by omega]; rfl
      · rw [show (b + 2 * l) % 2 = 1 by omega, show (b + (2 * l + 1)) % 2 = 0 by omega]; rfl
  have h1 : ∑ x : Fin n, spin (decide ((x : ℕ) % 2 = 1)) = 0 := by
    obtain ⟨l, hl⟩ := hn
    have := hpair 0 l
    simp only [Nat.zero_add] at this
    rw [Fin.sum_univ_eq_sum_range (fun i => spin (decide (i % 2 = 1))) n, hl, ← two_mul, this]
  have h2 : ∑ x ∈ block n a (wordLen m), spin (decide ((x : ℕ) % 2 = 1)) = 0 := by
    rw [← hpair a (2 * m + 5)]
    have hk : wordLen m = 2 * (2 * m + 5) := by unfold wordLen; ring
    refine Finset.sum_bij' (fun x _ => (x : ℕ) - a) (fun i hi => ⟨a + i, by have := Finset.mem_range.1 hi; omega⟩)
      (fun x hx => ?_) (fun i hi => ?_) (fun x hx => ?_) (fun i hi => ?_) fun x hx => ?_
    · rw [mem_block] at hx; exact Finset.mem_range.2 (by omega)
    · have := Finset.mem_range.1 hi
      rw [mem_block]; simp only; omega
    · rw [mem_block] at hx; exact Fin.ext (by simp only; omega)
    · simp only; omega
    · rw [mem_block] at hx
      rw [show a + ((x : ℕ) - a) = x by omega]
  rw [altWord, magnetization_glueWord h, restMag]
  have h3 := Finset.sum_add_sum_compl (block n a (wordLen m)) fun x : Fin n => spin (decide ((x : ℕ) % 2 = 1))
  rw [h1, h2, zero_add] at h3
  rw [← h3, ← Finset.sum_subtype_of_mem (p := fun x => x ∉ block n a (wordLen m))
    (f := fun x : Fin n => spin (decide ((x : ℕ) % 2 = 1))) (s := (block n a (wordLen m))ᶜ)
      (fun x hx => Finset.mem_compl.1 hx)]
  refine Finset.sum_congr (Finset.eq_univ_of_forall fun x => ?_).symm fun x _ => rfl
  rw [Finset.mem_subtype, Finset.mem_compl]
  exact x.2

/-- An operator whose entries leave the exterior unchanged and do not depend on it. -/
theorem wordAt_mul_inj_altWord (h : a + wordLen m ≤ n) (A : Matrix (SignVec m) (SignVec m) ℂ) :
    wordAt n m a h A * inj (altWord n m a) = inj (altWord n m a) * A := by
  ext σ s
  rw [mul_inj_apply]
  by_cases hσ : ∃ s', σ = altWord n m a s'
  · obtain ⟨s', rfl⟩ := hσ
    rw [inj_mul_apply (altWord_injective h)]
    exact wordAt_apply_word (fun x hx => by rw [altWord_off s hx, altWord_off s' hx]) (window_glueWord h _)
      (window_glueWord h _)
  · rw [inj_mul_apply_eq_zero _ fun s' hs' => hσ ⟨s', hs'⟩]
    by_contra h0
    obtain ⟨⟨s', hs'⟩, -, h3⟩ := wordAt_ne_zero h0
    exact hσ ⟨s', eq_glueWord h hs' fun x hx => (h3 x hx).trans (altWord_off s hx)⟩

namespace WordFamily

variable (F : WordFamily) {j : ℕ}

/-- Lines 1250-1252, for every word family, every bridge weight (so every `λ`) and every `n`: on the vectors `φ ⊗` (alternating
exterior), `φ ∈ 𝓚_m`, every bridge vanishes, since there is only one word, and every `V_{I'}` with `I' ≠ I` vanishes; the boundary bonds
act as scalars. So `H_n` acts as `K(v_I, t_I) + c`, and an eigenvector `φ` of `K(v_I, t_I)` gives an eigenvector of `H_n`. -/
theorem hamiltonian_mul_inj_altWord (hj : F.j₀ ≤ j) (h : a + wordLen (F.size j) ≤ n) (γ : ℝ) (ω : Disorder n) :
    (∀ (i b r : ℕ) (h1 : b + wordLen (F.size i) ≤ n) (h2 : b + r + wordLen (F.size i) ≤ n), F.j₀ ≤ i → r ∈ F.dist i →
        bridgeAt n (F.size i) b (b + r) h1 h2 * inj (altWord n (F.size j) a) = 0) ∧
      (∀ (m' a' : ℕ) (h' : a' + wordLen m' ≤ n), ¬(m' = F.size j ∧ a' = a) →
        wordVAt n m' a' h' * inj (altWord n (F.size j) a) = 0) ∧
      ∃ c : ℝ, hamiltonian F.toW γ ω * inj (altWord n (F.size j) a) = inj (altWord n (F.size j) a) *
          (opK (effField γ ω (F.size j) a h) (F.wordT γ ω j a h) + (c : ℂ) • 1) ∧
        ∀ (φ : SignVec (F.size j) → ℂ) (E : ℝ), opK (effField γ ω (F.size j) a h) (F.wordT γ ω j a h) *ᵥ φ = (E : ℂ) • φ →
          hamiltonian F.toW γ ω *ᵥ (inj (altWord n (F.size j) a) *ᵥ φ) =
            ((E + c : ℝ) : ℂ) • (inj (altWord n (F.size j) a) *ᵥ φ) := by
  have hbr : ∀ (i b r : ℕ) (h1 : b + wordLen (F.size i) ≤ n) (h2 : b + r + wordLen (F.size i) ≤ n), F.j₀ ≤ i → r ∈ F.dist i →
        bridgeAt n (F.size i) b (b + r) h1 h2 * inj (altWord n (F.size j) a) = 0 := by
    intro i b r h1 h2 hi hr
    ext σ s
    rw [mul_inj_apply]
    by_contra h0
    obtain ⟨-, -, h3, h4, -⟩ := bridgeAt_ne_zero h0
    have h5 := (altWord_only h s h3).2
    have h6 := (altWord_only h s h4).2
    have := F.dist_ge hi hr
    have := F.wordLen_size_ge hi
    omega
  have hV : ∀ (m' a' : ℕ) (h' : a' + wordLen m' ≤ n), ¬(m' = F.size j ∧ a' = a) →
        wordVAt n m' a' h' * inj (altWord n (F.size j) a) = 0 := by
    intro m' a' h' hne
    ext σ s
    rw [mul_inj_apply]
    by_contra h0
    exact hne (altWord_only h s (wordAt_ne_zero h0).2.1)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ s, clEnergy γ ω (altWord n (F.size j) a s) =
      signDot s (effField γ ω (F.size j) a h) + c := by
    refine ⟨clEnergy γ ω (altWord n (F.size j) a fun _ => true) -
      signDot (fun _ => true) (effField γ ω (F.size j) a h), fun s => ?_⟩
    have := clEnergy_sub (h := h) γ ω (σ := altWord n (F.size j) a s) (τ := altWord n (F.size j) a fun _ => true)
      (fun x hx => by rw [altWord_off _ hx, altWord_off _ hx]) (window_glueWord h _) (window_glueWord h _)
    simp only at this
    linarith
  have key : hamiltonian F.toW γ ω * inj (altWord n (F.size j) a) = inj (altWord n (F.size j) a) *
          (opK (effField γ ω (F.size j) a h) (F.wordT γ ω j a h) + (c : ℂ) • 1) := by
    have hk0 : 0 < wordLen (F.size j) := by unfold wordLen; omega
    set I₀ := Interval.ofStartLen a (wordLen (F.size j)) hk0 h with hI₀
    have h1 : ∀ I : Interval n, I ≠ I₀ → I.place (F.wordSum I.len) * inj (altWord n (F.size j) a) = 0 := by
      intro I hI
      rcases F.place_wordSum I with h0 | ⟨i, hi, hl, he⟩
      · rw [h0, Matrix.zero_mul]
      · rw [he]
        refine hV _ _ _ fun hc => hI ?_
        have hl' : I.len = wordLen (F.size j) := by rw [hl, hc.1]
        rw [Interval.eq_ofStartLen hk0 hl', hI₀]
        simp only [hc.2]
    have h2 : ∀ I : Interval n, I.place (F.bridgeSum I.len) * inj (altWord n (F.size j) a) = 0 := by
      intro I
      rcases F.place_bridgeSum I with h0 | ⟨i, r, hi, hr, hl, he⟩
      · rw [h0, Matrix.zero_mul]
      · rw [he]; exact hbr _ _ _ _ _ hi hr
    have h3 : clOp γ ω * inj (altWord n (F.size j) a) = inj (altWord n (F.size j) a) *
        (diagonal (fun s => (signDot s (effField γ ω (F.size j) a h) : ℂ)) + (c : ℂ) • 1) := by
      rw [clOp_eq_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_add]
      ext σ s
      rw [diagonal_mul, mul_diagonal]
      unfold inj
      split_ifs with hs
      · subst hs
        rw [hc s, mul_one, one_mul]
        simp
      · simp
    have h4 : ((γ ^ I₀.len * F.wordWt I₀.len * amplitude ω I₀ : ℝ) : ℂ) • I₀.place (F.wordSum I₀.len) =
        (F.wordT γ ω j a h : ℂ) • wordAt n (F.size j) a h (opV (F.size j)) := by
      rw [place_ofStartLen, Interval.len_ofStartLen hk0 h, F.wordSum_eq hj rfl, placeAt_wordTerm rfl]
      rfl
    rw [hamiltonian_eq, Matrix.add_mul, Matrix.add_mul, Matrix.sum_mul, Matrix.sum_mul,
      Finset.sum_eq_single I₀ (fun I _ hI => by rw [Matrix.smul_mul, h1 I hI, smul_zero])
        (fun hI => absurd (Finset.mem_univ _) hI),
      Finset.sum_eq_zero fun I _ => by rw [Matrix.smul_mul, h2 I, smul_zero], add_zero, h3, h4, Matrix.smul_mul,
      wordAt_mul_inj_altWord, ← Matrix.mul_smul, ← Matrix.mul_add]
    congr 1
    unfold opK
    abel
  refine ⟨hbr, hV, c, key, fun φ E hφ => ?_⟩
  rw [mulVec_mulVec, key, ← mulVec_mulVec, add_mulVec, hφ, smul_mulVec, one_mulVec, ← add_smul, mulVec_smul]
  push_cast
  rfl

end WordFamily

end SpinCorrelations

end
