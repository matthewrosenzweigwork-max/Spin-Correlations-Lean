module

public import SpinCorrelations.Lib.Chain.OneWord
public import SpinCorrelations.Lib.Chain.Commute

/-!
# Two words and a rest configuration in `𝓕_T` (lines 1275-1296, 1317-1329)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker

section Glue

variable {n m a b : ℕ}

theorem glueTwo_of_notMem (p : (SignVec m × SignVec m) × RestConfig (twoBlocks n m a b)) {x : Fin n}
    (hx : x ∉ twoBlocks n m a b) : glueTwo n m a b p x = p.2 ⟨x, hx⟩ := by
  rw [glueTwo, glue, dite_eq_right hx]

theorem window_glueTwo_left (h : a + wordLen m ≤ n) (p : (SignVec m × SignVec m) × RestConfig (twoBlocks n m a b)) :
    window a h (glueTwo n m a b p) = word p.1.1 := by
  rw [← window_wordPattern h p.1.1]
  refine window_congr h fun x hx => ?_
  have hx' : x ∈ twoBlocks n m a b := Finset.subset_union_left hx
  rw [glueTwo, glue, dite_eq_left hx', ite_eq_left hx]

theorem window_glueTwo_right (h : b + wordLen m ≤ n) (hab : Disjoint (block n a (wordLen m)) (block n b (wordLen m)))
    (p : (SignVec m × SignVec m) × RestConfig (twoBlocks n m a b)) :
    window b h (glueTwo n m a b p) = word p.1.2 := by
  rw [← window_wordPattern h p.1.2]
  refine window_congr h fun x hx => ?_
  have hx' : x ∈ twoBlocks n m a b := Finset.subset_union_right hx
  rw [glueTwo, glue, dite_eq_left hx',
    ite_eq_right (Finset.disjoint_right.1 hab hx)]

theorem eq_glueTwo (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n)
    (hab : Disjoint (block n a (wordLen m)) (block n b (wordLen m))) {σ : Config n}
    {p : (SignVec m × SignVec m) × RestConfig (twoBlocks n m a b)} (hs : window a ha σ = word p.1.1)
    (hs' : window b hb σ = word p.1.2) (hr : ∀ x (hx : x ∉ twoBlocks n m a b), σ x = p.2 ⟨x, hx⟩) :
    σ = glueTwo n m a b p := by
  funext x
  by_cases hx : x ∈ twoBlocks n m a b
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact eq_of_window ha (hs.trans (window_glueTwo_left ha p).symm) hx
    · exact eq_of_window hb (hs'.trans (window_glueTwo_right hb hab p).symm) hx
  · rw [glueTwo_of_notMem p hx, hr x hx]

theorem glueTwo_injective (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n)
    (hab : Disjoint (block n a (wordLen m)) (block n b (wordLen m))) : Function.Injective (glueTwo n m a b) := by
  intro p q hpq
  refine Prod.ext (Prod.ext (word_injective ?_) (word_injective ?_)) (funext fun x => ?_)
  · rw [← window_glueTwo_left ha, ← window_glueTwo_left ha, hpq]
  · rw [← window_glueTwo_right hb hab, ← window_glueTwo_right hb hab, hpq]
  · rw [← glueTwo_of_notMem p x.2, ← glueTwo_of_notMem q x.2, hpq]

theorem magnetization_glueTwo (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n)
    (hab : Disjoint (block n a (wordLen m)) (block n b (wordLen m)))
    (p : (SignVec m × SignVec m) × RestConfig (twoBlocks n m a b)) :
    magnetization (glueTwo n m a b p) = restMag p.2 := by
  rw [magnetization_eq_of_hasWord (h := ha) ⟨_, window_glueTwo_left ha p⟩]
  have h1 := magnetization_split hb (glueTwo n m a b p)
  rw [window_glueTwo_right hb hab, (magnetization_word _).1, zero_add,
    magnetization_eq_of_hasWord (h := ha) ⟨_, window_glueTwo_left ha p⟩] at h1
  have hsum : ∑ x ∈ block n b (wordLen m), spin (glueTwo n m a b p x) = 0 := by
    have h2 := Finset.sum_add_sum_compl (block n b (wordLen m)) fun x => spin (glueTwo n m a b p x)
    have h3 := magnetization_split hb (glueTwo n m a b p)
    rw [window_glueTwo_right hb hab, (magnetization_word _).1, zero_add] at h3
    unfold magnetization at h3
    rw [h3] at h2
    linarith
  have hsub : block n b (wordLen m) ⊆ (block n a (wordLen m))ᶜ := fun x hx =>
    Finset.mem_compl.2 (Finset.disjoint_right.1 hab hx)
  rw [← Finset.sum_sdiff hsub, hsum, add_zero, restMag,
    ← Finset.sum_subtype_of_mem (p := fun x => x ∉ twoBlocks n m a b) (f := fun x => spin (glueTwo n m a b p x))]
  · refine Finset.sum_congr (Finset.eq_univ_of_forall fun x => ?_) fun x _ => ?_
    · rw [Finset.mem_subtype, Finset.mem_sdiff, Finset.mem_compl, ← not_or, ← Finset.mem_union]
      exact x.2
    · rw [glueTwo_of_notMem p x.2]
  · intro x hx
    rw [Finset.mem_sdiff, Finset.mem_compl] at hx
    rw [twoBlocks, Finset.mem_union, not_or]
    exact hx

end Glue

namespace WordFamily

variable (F : WordFamily) {n j a b : ℕ}

theorem glueFree_injective (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j)))) :
    Function.Injective (F.glueFree n j a b) := by
  intro p q hpq
  have h1 : (p.1, p.2.1) = (q.1, q.2.1) := glueTwo_injective ha hb hab hpq
  exact Prod.ext (Prod.mk.inj h1).1 (Subtype.ext (Prod.mk.inj h1).2)

/-- The spins on a block that misses the two selected ones are those of the rest configuration. -/
theorem hasWord_glueTwo_iff {n m a b c m' : ℕ} (hc : c + wordLen m' ≤ n)
    (hd : Disjoint (block n c (wordLen m')) (twoBlocks n m a b))
    (p : (SignVec m × SignVec m) × RestConfig (twoBlocks n m a b)) :
    HasWord m' c hc (glueTwo n m a b p) ↔ HasWord m' c hc (glue _ (fun _ => false) p.2) := by
  have h : ∀ x ∈ block n c (wordLen m'), glueTwo n m a b p x = glue _ (fun _ => false) p.2 x := by
    intro x hx
    have hx' := Finset.disjoint_left.1 hd hx
    rw [glueTwo_of_notMem p hx', glue, dite_eq_right hx']
  exact ⟨fun hw => hw.congr h, fun hw => hw.congr fun x hx => (h x hx).symm⟩

/-- On the span of the `|w(s)⟩ ⊗ |w(s')⟩ ⊗ |ρ⟩`, `ρ ∈ 𝓕_T`, there is no word on the intervals of `T`. -/
theorem glueFree_noWord (p : (SignVec (F.size j) × SignVec (F.size j)) × F.FreeRest n j a b) {c : ℕ}
    (hc : c + wordLen (F.size j) ≤ n) (hd : Disjoint (block n c (wordLen (F.size j))) (twoBlocks n (F.size j) a b))
    (hr : ∃ r ∈ F.dist j, c + r = a ∨ a + r = c ∨ c + r = b ∨ b + r = c) :
    ¬HasWord (F.size j) c hc (F.glueFree n j a b p) := by
  rw [glueFree, hasWord_glueTwo_iff hc hd]
  exact p.2.2 c hc hd hr

/-- Lines 1317-1318: if `A` commutes with all `P_I`, it maps the span of the `|w(s)⟩ ⊗ |w(s')⟩ ⊗ |ρ⟩`, `ρ ∈ 𝓕_T`,
to itself. The hypothesis holds for `H_n` by `commute_wordProjAt_hamiltonian`. -/
theorem range_invariant (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j)))) {A : Op n}
    (hA : ∀ (c : ℕ) (hc : c + wordLen (F.size j) ≤ n), Commute (wordProjAt n (F.size j) c hc) A) {σ : Config n}
    {p : (SignVec (F.size j) × SignVec (F.size j)) × F.FreeRest n j a b} (h0 : A σ (F.glueFree n j a b p) ≠ 0) :
    ∃ q, σ = F.glueFree n j a b q := by
  obtain ⟨s, hs⟩ := (hasWord_iff_of_commute (hA a ha) h0).2 ⟨_, window_glueTwo_left ha _⟩
  obtain ⟨s', hs'⟩ := (hasWord_iff_of_commute (hA b hb) h0).2 ⟨_, window_glueTwo_right hb hab _⟩
  let ρ : RestConfig (twoBlocks n (F.size j) a b) := fun x => σ x
  have hσ : σ = glueTwo n (F.size j) a b ((s, s'), ρ) := eq_glueTwo ha hb hab hs hs' fun x hx => rfl
  refine ⟨((s, s'), ⟨ρ, fun c hc hd hr hw => ?_⟩), hσ⟩
  refine F.glueFree_noWord p hc hd hr ((hasWord_iff_of_commute (hA c hc) h0).1 ?_)
  rw [hσ, hasWord_glueTwo_iff hc hd]
  exact hw

/-- An operator supported off the two word blocks that commutes with all `P_I` acts on the rest only. -/
theorem mem_restFree_of_supportedIn (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j)))) {S : Finset (Fin n)}
    (hS : Disjoint S (twoBlocks n (F.size j) a b)) {A : Op n} (hA : SupportedIn S A)
    (hA' : ∀ (c : ℕ) (hc : c + wordLen (F.size j) ≤ n), Commute (wordProjAt n (F.size j) c hc) A) :
    A ∈ restSubmodule (F.glueFree n j a b) := by
  have hS' : ∀ x ∈ twoBlocks n (F.size j) a b, x ∉ S := fun x hx hx' => Finset.disjoint_left.1 hS hx' hx
  -- two glued configurations with the same words agree on the blocks
  have hsame : ∀ (s : SignVec (F.size j) × SignVec (F.size j)) (ρ ρ' : F.FreeRest n j a b),
      ∀ x ∈ twoBlocks n (F.size j) a b, F.glueFree n j a b (s, ρ) x = F.glueFree n j a b (s, ρ') x := by
    intro s ρ ρ' x hx
    simp only [glueFree, glueTwo, glue]
    rw [dite_eq_left hx, dite_eq_left hx]
  have hout : ∀ (p : (SignVec (F.size j) × SignVec (F.size j)) × F.FreeRest n j a b) (x : Fin n)
      (hx : x ∉ twoBlocks n (F.size j) a b), F.glueFree n j a b p x = p.2.1 ⟨x, hx⟩ :=
    fun p x hx => glueTwo_of_notMem _ hx
  refine mem_restSubmodule_of (F.glueFree_injective ha hb hab) (fun σ s ρ h0 => ?_) fun s s' ρ ρ' => ?_
  · obtain ⟨⟨t, ρ'⟩, rfl⟩ := F.range_invariant ha hb hab hA' h0
    refine ⟨ρ', ?_⟩
    have h1 : ∀ x ∈ twoBlocks n (F.size j) a b, F.glueFree n j a b (t, ρ') x = F.glueFree n j a b (s, ρ) x :=
      fun x hx => by by_contra hc; exact h0 (hA.apply_eq_zero (hS' x hx) hc)
    funext x
    by_cases hx : x ∈ twoBlocks n (F.size j) a b
    · rw [h1 x hx, hsame s ρ ρ' x hx]
    · rw [hout _ x hx, hout _ x hx]
  · by_cases hρ : ∀ x : {x : Fin n // x ∉ twoBlocks n (F.size j) a b}, (x : Fin n) ∉ S → ρ'.1 x = ρ.1 x
    · have h2 : ∀ (s : SignVec (F.size j) × SignVec (F.size j)) x, x ∉ S →
          F.glueFree n j a b (s, ρ') x = F.glueFree n j a b (s, ρ) x := by
        intro s x hx
        by_cases hb : x ∈ twoBlocks n (F.size j) a b
        · exact hsame s ρ' ρ x hb
        · rw [hout _ x hb, hout _ x hb]; exact hρ ⟨x, hb⟩ hx
      refine hA.apply_congr (h2 s) (h2 s') (fun x hx => ?_) (fun x hx => ?_)
      · have hb := Finset.disjoint_left.1 hS hx
        rw [hout _ x hb, hout _ x hb]
      · have hb := Finset.disjoint_left.1 hS hx
        rw [hout _ x hb, hout _ x hb]
    · push Not at hρ
      obtain ⟨x, hx, hne⟩ := hρ
      rw [hA.apply_eq_zero hx, hA.apply_eq_zero hx]
      · rw [hout _ x x.2, hout _ x x.2]; exact hne
      · rw [hout _ x x.2, hout _ x x.2]; exact hne

end WordFamily

end SpinCorrelations

end
