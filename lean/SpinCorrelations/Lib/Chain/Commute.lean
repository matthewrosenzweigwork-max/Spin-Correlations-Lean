module

public import SpinCorrelations.Lib.Chain.Terms

/-!
# The word projections commute with the Hamiltonian (lines 306-309, 639-649)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

/-- The operators commuting with `P`. -/
def commSubmodule {n : ℕ} (P : Op n) : Submodule ℂ (Op n) where
  carrier := {A | Commute P A}
  add_mem' h h' := Commute.add_right h h'
  zero_mem' := Commute.zero_right P
  smul_mem' c _ h := Commute.smul_right h c

@[simp] theorem mem_commSubmodule {n : ℕ} {P A : Op n} : A ∈ commSubmodule P ↔ Commute P A := Iff.rfl

section

variable {n m a : ℕ} {h : a + wordLen m ≤ n}

/-- `P_I` commutes with every operator on the word subspace of any word interval: by nonoverlap, or because the
intervals are equal or disjoint. -/
theorem commute_wordProjAt_wordAt {m' a' : ℕ} {h' : a' + wordLen m' ≤ n}
    (B : Matrix (SignVec m') (SignVec m') ℂ) : Commute (wordProjAt n m a h) (wordAt n m' a' h' B) := by
  by_cases hd : Disjoint (block n a (wordLen m)) (block n a' (wordLen m'))
  · exact (supportedIn_wordAt (h := h) 1).commute hd (supportedIn_wordAt B)
  · by_cases he : m = m' ∧ a = a'
    · obtain ⟨rfl, rfl⟩ := he
      rw [wordProjAt_eq, commute_iff_eq, ← wordAt_mul, ← wordAt_mul, Matrix.mul_one, Matrix.one_mul]
    · rw [wordProjAt_eq, commute_iff_eq, wordAt_mul_eq_zero 1 he hd B,
        wordAt_mul_eq_zero B (fun h => he ⟨h.1.symm, h.2.symm⟩) (fun h => hd h.symm) 1]

variable {m' b c : ℕ} {hb : b + wordLen m' ≤ n} {hc : c + wordLen m' ≤ n}

/-- Lines 646-647: a bridge with an end on `I` preserves the word subspace on `I`; it commutes with
`P_I`. -/
theorem commute_wordProjAt_bridgeAt_of_eq (he : m = m' ∧ (a = b ∨ a = c)) :
    Commute (wordProjAt n m a h) (bridgeAt n m' b c hb hc) := by
  obtain ⟨rfl, rfl | rfl⟩ := he
  · exact commute_wordProjAt_of fun σ τ h0 =>
      ⟨fun _ => (bridgeAt_ne_zero h0).2.2.1, fun _ => (bridgeAt_ne_zero h0).1⟩
  · exact commute_wordProjAt_of fun σ τ h0 =>
      ⟨fun _ => (bridgeAt_ne_zero h0).2.2.2.1, fun _ => (bridgeAt_ne_zero h0).2.1⟩

/-- Line 645: if an end of a bridge meets `I` and differs from `I`, both products of the bridge with `P_I`
vanish. -/
theorem wordProjAt_mul_bridgeAt_eq_zero
    (he : (¬(m = m' ∧ a = b) ∧ ¬Disjoint (block n a (wordLen m)) (block n b (wordLen m'))) ∨
      (¬(m = m' ∧ a = c) ∧ ¬Disjoint (block n a (wordLen m)) (block n c (wordLen m')))) :
    wordProjAt n m a h * bridgeAt n m' b c hb hc = 0 ∧ bridgeAt n m' b c hb hc * wordProjAt n m a h = 0 := by
  classical
  have key : ∀ σ : Config n, HasWord m a h σ → HasWord m' b hb σ → HasWord m' c hc σ → False := by
    intro σ h1 h2 h3
    rcases he with ⟨hne, hd⟩ | ⟨hne, hd⟩
    · exact hne (h1.unique h2 hd)
    · exact hne (h1.unique h3 hd)
  rw [wordProjAt_eq_diagonal.1]
  constructor
  · ext σ τ
    rw [diagonal_mul]
    by_contra h0
    have h1 := bridgeAt_ne_zero (right_ne_zero_of_mul h0)
    have h2 := left_ne_zero_of_mul h0
    exact key σ (by by_contra h3; exact h2 (ite_eq_right h3)) h1.1 h1.2.1
  · ext σ τ
    rw [mul_diagonal]
    by_contra h0
    have h1 := bridgeAt_ne_zero (left_ne_zero_of_mul h0)
    have h2 := right_ne_zero_of_mul h0
    exact key τ (by by_contra h3; exact h2 (ite_eq_right h3)) h1.2.2.1 h1.2.2.2.1

/-- Lines 647-648: if both ends of a bridge miss `I`, the bridge acts as the identity on `I`, even if its
middle crosses `I`, and commutes with `P_I`. -/
theorem commute_wordProjAt_bridgeAt_of_disjoint
    (hd : Disjoint (block n a (wordLen m)) (block n b (wordLen m')))
    (hd' : Disjoint (block n a (wordLen m)) (block n c (wordLen m'))) :
    SupportedIn (twoBlocks n m' b c) (bridgeAt n m' b c hb hc) ∧
      Disjoint (block n a (wordLen m)) (twoBlocks n m' b c) ∧
        Commute (wordProjAt n m a h) (bridgeAt n m' b c hb hc) := by
  have hD : Disjoint (block n a (wordLen m)) (twoBlocks n m' b c) := Finset.disjoint_union_right.2 ⟨hd, hd'⟩
  exact ⟨supportedIn_bridgeAt hb hc, hD, (supportedIn_wordAt (h := h) 1).commute hD (supportedIn_bridgeAt hb hc)⟩

theorem commute_wordProjAt_bridgeAt : Commute (wordProjAt n m a h) (bridgeAt n m' b c hb hc) := by
  by_cases h1 : m = m' ∧ (a = b ∨ a = c)
  · exact commute_wordProjAt_bridgeAt_of_eq h1
  by_cases h2 : Disjoint (block n a (wordLen m)) (block n b (wordLen m'))
  · by_cases h3 : Disjoint (block n a (wordLen m)) (block n c (wordLen m'))
    · exact (commute_wordProjAt_bridgeAt_of_disjoint h2 h3).2.2
    · have := wordProjAt_mul_bridgeAt_eq_zero (h := h) (hb := hb) (hc := hc)
        (Or.inr ⟨fun h => h1 ⟨h.1, Or.inr h.2⟩, h3⟩)
      rw [commute_iff_eq, this.1, this.2]
  · have := wordProjAt_mul_bridgeAt_eq_zero (h := h) (hb := hb) (hc := hc)
      (Or.inl ⟨fun h => h1 ⟨h.1, Or.inl h.2⟩, h2⟩)
    rw [commute_iff_eq, this.1, this.2]

/-- Lines 639, 645-649: every `P_I` commutes with `H_n`, for every word family, all real `γ`, `λ` and every
realization. With `F = mainFamily λ` this is the claim for `W(λ)`; with `agreeFamily`, `fastFamily` it is the claim for the
variants. -/
theorem commute_wordProjAt_hamiltonian (F : WordFamily) (γ : ℝ) (ω : Disorder n) :
    Commute (wordProjAt n m a h) (hamiltonian F.toW γ ω) :=
  F.hamiltonian_mem (commSubmodule _) (fun d => wordProjAt_eq_diagonal.2 d)
    (fun _ _ _ _ => commute_wordProjAt_wordAt _) (fun _ _ _ _ _ _ _ => commute_wordProjAt_bridgeAt) γ ω

end

end SpinCorrelations

end
