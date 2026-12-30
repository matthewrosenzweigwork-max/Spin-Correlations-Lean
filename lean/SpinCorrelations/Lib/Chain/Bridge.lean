module

public import SpinCorrelations.Lib.Chain.WordAt
public import SpinCorrelations.Definitions

/-!
# Bridges placed in the chain (lines 609-616, 645-648)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

theorem omegaVec_word {m : ℕ} (s s' : SignVec m) : omegaVec m (word s, word s') = omegaSign m (s, s') := by
  have h : ∀ (v : SignVec m → ℂ) (s : SignVec m), (wordIso m *ᵥ v) (word s) = v s := by
    intro v s
    simp [mulVec, dotProduct, wordIso, word_injective.eq_iff]
  simp only [omegaVec, omegaSign, h]

theorem omegaVec_ne_zero {m : ℕ} {p : Config (wordLen m) × Config (wordLen m)} (h : omegaVec m p ≠ 0) :
    (∃ s, p.1 = word s) ∧ ∃ s, p.2 = word s := by
  have h0 : ∀ (v : SignVec m → ℂ) (σ : Config (wordLen m)), (¬∃ s, σ = word s) → (wordIso m *ᵥ v) σ = 0 := by
    intro v σ hσ
    have : ∀ s, σ ≠ word s := fun s hs => hσ ⟨s, hs⟩
    simp [mulVec, dotProduct, wordIso, this]
  constructor
  · by_contra hc
    exact h (by simp [omegaVec, h0 _ _ hc])
  · by_contra hc
    exact h (by simp [omegaVec, h0 _ _ hc])

@[simp] theorem mem_twoBlocks {n m a b : ℕ} {x : Fin n} : x ∈ twoBlocks n m a b ↔
    (a ≤ (x : ℕ) ∧ (x : ℕ) < a + wordLen m) ∨ (b ≤ (x : ℕ) ∧ (x : ℕ) < b + wordLen m) := by
  simp [twoBlocks]

/-- The bridge `|Ω_m⟩⟨Ω_m|` on the two blocks of `k_m` sites with `a` and `b` sites to their left, tensored with the
identity on all other sites, (2.12). -/
noncomputable def bridgeAt (n m a b : ℕ) (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n) : Op n :=
  fun σ τ =>
    if ∀ x, x ∉ twoBlocks n m a b → σ x = τ x then
      omegaVec m (window a ha σ, window b hb σ) * star (omegaVec m (window a ha τ, window b hb τ))
    else 0

/-- Rule 2 at the length `k_m + r`, placed in the chain. -/
theorem placeAt_bridgeTerm {n m a r ℓ : ℕ} {𝒟 : Finset ℕ} (hr : r ∈ 𝒟) (hℓ : ℓ = wordLen m + r) (h : a + ℓ ≤ n) :
    placeAt n a h (bridgeTerm m 𝒟 ℓ) = bridgeAt n m a (a + r) (by omega) (by omega) := by
  subst hℓ
  ext σ τ
  rw [bridgeTerm, dite_eq_left ⟨r, hr, rfl⟩]
  simp only [placeAt, onEnds, bridgeAt, window_window, ketbra, vecMulVec_apply, Pi.star_apply]
  have e : wordLen m + r - wordLen m = r := by omega
  have e2 : ∀ σ : Config n, window (ℓ := wordLen m) (a + (wordLen m + r - wordLen m)) (by omega) σ =
      window (a + r) (by omega) σ := by
    intro σ; congr 1; omega
  simp only [e2, Nat.add_zero]
  by_cases h1 : ∀ x : Fin n, x ∉ twoBlocks n m a (a + r) → σ x = τ x
  · rw [ite_eq_left h1, ite_eq_left, ite_eq_left]
    · intro x hx hx'
      exact h1 _ (by rw [mem_twoBlocks]; simp only; omega)
    · intro x hx
      exact h1 _ (by rw [mem_twoBlocks]; omega)
  · rw [ite_eq_right h1]
    split_ifs with h2 h3
    · refine absurd (fun x hx => ?_) h1
      rw [mem_twoBlocks] at hx
      by_cases hx' : (x : ℕ) < a ∨ a + (wordLen m + r) ≤ x
      · exact h2 x hx'
      · have := h3 ⟨x - a, by omega⟩ (by simp only; omega) (by simp only; omega)
        simp only [window] at this
        have e : (⟨a + (x - a), by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
        rwa [e] at this
    · rfl
    · rfl

theorem bridgeTerm_eq_zero {m ℓ : ℕ} {𝒟 : Finset ℕ} (h : ¬∃ r ∈ 𝒟, ℓ = wordLen m + r) :
    bridgeTerm m 𝒟 ℓ = 0 := by rw [bridgeTerm, dite_eq_right h]

/-- Rule 1 at the length `k_m`, placed in the chain. -/
theorem placeAt_wordTerm {n m a ℓ : ℕ} (hℓ : ℓ = wordLen m) (h : a + ℓ ≤ n) :
    placeAt n a h (wordTerm m ℓ) = wordAt n m a (by omega) (opV m) := by
  subst hℓ
  rw [wordTerm, dite_eq_left rfl, placeAt_placeAt]
  rfl

theorem wordTerm_eq_zero {m ℓ : ℕ} (h : ℓ ≠ wordLen m) : wordTerm m ℓ = 0 := by
  rw [wordTerm, dite_eq_right h]

section Entries

variable {n m a b : ℕ} {ha : a + wordLen m ≤ n} {hb : b + wordLen m ≤ n}

/-- An entry of a bridge that is not zero joins two configurations with words on both ends that agree elsewhere. -/
theorem bridgeAt_ne_zero {σ τ : Config n} (h : bridgeAt n m a b ha hb σ τ ≠ 0) :
    HasWord m a ha σ ∧ HasWord m b hb σ ∧ HasWord m a ha τ ∧ HasWord m b hb τ ∧
      ∀ x, x ∉ twoBlocks n m a b → σ x = τ x := by
  unfold bridgeAt at h
  split_ifs at h with h1
  · have h2 := omegaVec_ne_zero (left_ne_zero_of_mul h)
    have h3 := omegaVec_ne_zero (star_ne_zero.1 (right_ne_zero_of_mul h))
    exact ⟨h2.1, h2.2, h3.1, h3.2, h1⟩
  · exact absurd rfl h

theorem bridgeAt_apply_word {σ τ : Config n} (hst : ∀ x, x ∉ twoBlocks n m a b → σ x = τ x)
    {s t s' t' : SignVec m} (hs : window a ha σ = word s) (ht : window b hb σ = word t)
    (hs' : window a ha τ = word s') (ht' : window b hb τ = word t') :
    bridgeAt n m a b ha hb σ τ = ketbra (omegaSign m) (omegaSign m) (s, t) (s', t') := by
  rw [bridgeAt, ite_eq_left hst, hs, ht, hs', ht', omegaVec_word, omegaVec_word]
  rfl

end Entries

/-- A matrix whose entries vanish unless the configurations agree outside `S`, and depend only on the spins in `S`
otherwise, is an operator supported in `S`. -/
theorem supportedIn_of {n : ℕ} {S : Finset (Fin n)} {A : Op n}
    (h0 : ∀ σ τ, A σ τ ≠ 0 → ∀ x, x ∉ S → σ x = τ x)
    (h1 : ∀ σ τ σ' τ' : Config n, (∀ x, x ∉ S → σ x = τ x) → (∀ x, x ∉ S → σ' x = τ' x) →
      (∀ x ∈ S, σ x = σ' x) → (∀ x ∈ S, τ x = τ' x) → A σ τ = A σ' τ') : SupportedIn S A := by
  refine ⟨fun f g => A (fun x => if h : x ∈ S then f ⟨x, h⟩ else false)
    (fun x => if h : x ∈ S then g ⟨x, h⟩ else false), ?_⟩
  ext σ τ
  simp only [onSites]
  split_ifs with h
  · refine h1 _ _ _ _ h (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · simp [hx]
    · simp [hx]
    · simp [hx]
  · by_contra hc
    exact h (h0 σ τ hc)

theorem window_congr {n a ℓ : ℕ} (h : a + ℓ ≤ n) {σ σ' : Config n}
    (hσ : ∀ x ∈ block n a ℓ, σ x = σ' x) : window a h σ = window a h σ' := by
  funext i
  exact hσ _ (by rw [mem_block]; simp only; omega)

/-- Lines 647-648 (first part): the support of a bridge is the union of its ends. -/
theorem supportedIn_bridgeAt {n m a b : ℕ} (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n) :
    SupportedIn (twoBlocks n m a b) (bridgeAt n m a b ha hb) := by
  refine supportedIn_of (fun σ τ h => (bridgeAt_ne_zero h).2.2.2.2) fun σ τ σ' τ' h h' hσ hτ => ?_
  have hA : block n a (wordLen m) ⊆ twoBlocks n m a b := Finset.subset_union_left
  have hB : block n b (wordLen m) ⊆ twoBlocks n m a b := Finset.subset_union_right
  rw [bridgeAt, bridgeAt, ite_eq_left h, ite_eq_left h',
    window_congr ha fun x hx => hσ x (hA hx), window_congr hb fun x hx => hσ x (hB hx),
    window_congr ha fun x hx => hτ x (hA hx), window_congr hb fun x hx => hτ x (hB hx)]

end SpinCorrelations

end
