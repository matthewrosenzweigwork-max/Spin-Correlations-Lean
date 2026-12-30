module

public import SpinCorrelations.Lib.Chain.TwoGlue

/-!
# The reduction to two words (lines 1317-1329)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker

namespace WordFamily

variable (F : WordFamily) {n j a b : ℕ}

/-- The word on the left interval: `A ⊗ 1`. -/
theorem wordAt_left_mul_inj (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j))))
    (A : Matrix (SignVec (F.size j)) (SignVec (F.size j)) ℂ) :
    wordAt n (F.size j) a ha A * inj (F.glueFree n j a b) = inj (F.glueFree n j a b) * ((A ⊗ₖ 1) ⊗ₖ 1) := by
  refine mul_inj_eq_kronecker_one (F.glueFree_injective ha hb hab) (fun σ s ρ h0 => ?_) fun s s' ρ => ?_
  · obtain ⟨⟨t, ht⟩, _, h3⟩ := wordAt_ne_zero h0
    refine ⟨(t, s.2), eq_glueTwo ha hb hab ht ?_ fun x hx => ?_⟩
    · rw [window_congr hb fun x hx => h3 x (Finset.disjoint_right.1 hab hx)]
      exact window_glueTwo_right hb hab _
    · rw [h3 x fun hc => hx (Finset.subset_union_left hc)]
      exact glueTwo_of_notMem _ hx
  · rw [kroneckerMap_apply]
    by_cases h2 : s'.2 = s.2
    · rw [h2, Matrix.one_apply_eq, mul_one]
      refine wordAt_apply_word (fun x hx => ?_) (window_glueTwo_left ha _) (window_glueTwo_left ha _)
      simp only [glueFree, glueTwo, glue]
      split_ifs
      · rw [h2]
      · rfl
    · rw [Matrix.one_apply_ne h2, mul_zero]
      by_contra h0
      have h3 := (wordAt_ne_zero h0).2.2
      have h4 := window_congr hb fun x hx => h3 x (Finset.disjoint_right.1 hab hx)
      rw [glueFree, glueFree, window_glueTwo_right hb hab, window_glueTwo_right hb hab] at h4
      exact h2 (word_injective h4)

/-- The word on the right interval: `1 ⊗ A`. -/
theorem wordAt_right_mul_inj (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j))))
    (A : Matrix (SignVec (F.size j)) (SignVec (F.size j)) ℂ) :
    wordAt n (F.size j) b hb A * inj (F.glueFree n j a b) = inj (F.glueFree n j a b) * ((1 ⊗ₖ A) ⊗ₖ 1) := by
  refine mul_inj_eq_kronecker_one (F.glueFree_injective ha hb hab) (fun σ s ρ h0 => ?_) fun s s' ρ => ?_
  · obtain ⟨⟨t, ht⟩, _, h3⟩ := wordAt_ne_zero h0
    refine ⟨(s.1, t), eq_glueTwo ha hb hab ?_ ht fun x hx => ?_⟩
    · rw [window_congr ha fun x hx => h3 x (Finset.disjoint_left.1 hab hx)]
      exact window_glueTwo_left ha _
    · rw [h3 x fun hc => hx (Finset.subset_union_right hc)]
      exact glueTwo_of_notMem _ hx
  · rw [kroneckerMap_apply]
    by_cases h2 : s'.1 = s.1
    · rw [h2, Matrix.one_apply_eq, one_mul]
      refine wordAt_apply_word (fun x hx => ?_) (window_glueTwo_right hb hab _) (window_glueTwo_right hb hab _)
      simp only [glueFree, glueTwo, glue]
      split_ifs with h3 h4
      · rw [h2]
      · exact absurd ((Finset.mem_union.1 h3).resolve_left h4) hx
      · rfl
    · rw [Matrix.one_apply_ne h2, zero_mul]
      by_contra h0
      have h3 := (wordAt_ne_zero h0).2.2
      have h4 := window_congr ha fun x hx => h3 x (Finset.disjoint_left.1 hab hx)
      rw [glueFree, glueFree, window_glueTwo_left ha, window_glueTwo_left ha] at h4
      exact h2 (word_injective h4)

/-- The bridge between the two selected intervals: `|Ω⟩⟨Ω|`. -/
theorem bridgeAt_mul_inj (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j)))) :
    bridgeAt n (F.size j) a b ha hb * inj (F.glueFree n j a b) =
      inj (F.glueFree n j a b) * (ketbra (omegaSign (F.size j)) (omegaSign (F.size j)) ⊗ₖ 1) := by
  refine mul_inj_eq_kronecker_one (F.glueFree_injective ha hb hab) (fun σ s ρ h0 => ?_) fun s s' ρ => ?_
  · obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩, _, _, h3⟩ := bridgeAt_ne_zero h0
    refine ⟨(t, t'), eq_glueTwo ha hb hab ht ht' fun x hx => ?_⟩
    rw [h3 x hx]
    exact glueTwo_of_notMem _ hx
  · refine bridgeAt_apply_word (fun x hx => ?_) (window_glueTwo_left ha _) (window_glueTwo_right hb hab _)
      (window_glueTwo_left ha _) (window_glueTwo_right hb hab _)
    simp only [glueFree]
    rw [glueTwo_of_notMem _ hx, glueTwo_of_notMem _ hx]

/-- The field and Ising terms on two words: `diag(s·v_L) + diag(s'·v_R)` and a function of the rest. -/
theorem clOp_mul_inj_glueFree (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j)))) (γ : ℝ) (ω : Disorder n) :
    ∃ e : F.FreeRest n j a b → ℂ, clOp γ ω * inj (F.glueFree n j a b) = inj (F.glueFree n j a b) *
      ((diagonal (fun s => (signDot s (effField γ ω (F.size j) a ha) : ℂ)) ⊗ₖ 1 +
        1 ⊗ₖ diagonal (fun s => (signDot s (effField γ ω (F.size j) b hb) : ℂ))) ⊗ₖ 1 + 1 ⊗ₖ diagonal e) := by
  let s₀ : SignVec (F.size j) := fun _ => true
  have hG : (diagonal (fun s => (signDot s (effField γ ω (F.size j) a ha) : ℂ)) ⊗ₖ 1 +
        1 ⊗ₖ diagonal (fun s => (signDot s (effField γ ω (F.size j) b hb) : ℂ)) :
        Matrix (SignVec (F.size j) × SignVec (F.size j)) (SignVec (F.size j) × SignVec (F.size j)) ℂ) =
      diagonal fun s => ((signDot s.1 (effField γ ω (F.size j) a ha) +
        signDot s.2 (effField γ ω (F.size j) b hb) : ℝ) : ℂ) := by
    rw [← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_add]
    congr 1
    funext s
    simp
  refine ⟨fun ρ => ((clEnergy γ ω (F.glueFree n j a b ((s₀, s₀), ρ)) - signDot s₀ (effField γ ω (F.size j) a ha) -
    signDot s₀ (effField γ ω (F.size j) b hb) : ℝ) : ℂ), ?_⟩
  rw [clOp_eq_diagonal, hG]
  refine diagonal_mul_inj (F.glueFree_injective ha hb hab) fun s ρ => ?_
  have h1 := clEnergy_sub (h := ha) γ ω (σ := F.glueFree n j a b (s, ρ)) (τ := F.glueFree n j a b ((s₀, s.2), ρ))
    (fun x hx => by
      simp only [glueFree, glueTwo, glue]
      split_ifs <;> rfl) (window_glueTwo_left ha _) (window_glueTwo_left ha _)
  have h2 := clEnergy_sub (h := hb) γ ω (σ := F.glueFree n j a b ((s₀, s.2), ρ)) (τ := F.glueFree n j a b ((s₀, s₀), ρ))
    (fun x hx => by
      simp only [glueFree, glueTwo, glue]
      split_ifs with h3 h4
      · rfl
      · exact absurd ((Finset.mem_union.1 h3).resolve_left h4) hx
      · rfl) (window_glueTwo_right hb hab _) (window_glueTwo_right hb hab _)
  rw [← Complex.ofReal_add]
  congr 1
  simp only at h1 h2
  linarith

/-- The word terms other than those of the two selected intervals act on the rest only: they miss both words, or vanish by
nonoverlap (lines 1323-1324). -/
theorem wordAt_mem_restFree {m' a' : ℕ} (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j)))) (h' : a' + wordLen m' ≤ n)
    (hne : ¬(m' = F.size j ∧ (a' = a ∨ a' = b))) (A : Matrix (SignVec m') (SignVec m') ℂ) :
    wordAt n m' a' h' A ∈ restSubmodule (F.glueFree n j a b) := by
  by_cases hd : Disjoint (block n a' (wordLen m')) (block n a (wordLen (F.size j)))
  · by_cases hd' : Disjoint (block n a' (wordLen m')) (block n b (wordLen (F.size j)))
    · exact F.mem_restFree_of_supportedIn ha hb hab (Finset.disjoint_union_right.2 ⟨hd, hd'⟩) (supportedIn_wordAt A)
        fun _ _ => commute_wordProjAt_wordAt A
    · refine mem_restSubmodule_of_zero fun σ p => ?_
      by_contra h0
      have := (wordAt_ne_zero h0).2.1.unique (h' := hb) ⟨_, window_glueTwo_right hb hab _⟩ hd'
      exact hne ⟨this.1, Or.inr this.2⟩
  · refine mem_restSubmodule_of_zero fun σ p => ?_
    by_contra h0
    have := (wordAt_ne_zero h0).2.1.unique (h' := ha) ⟨_, window_glueTwo_left ha _⟩ hd
    exact hne ⟨this.1, Or.inl this.2⟩

/-- Lines 1318-1322: every bridge of the family except the one between the two selected intervals acts on the
rest only. If an end meets a selected interval and differs from it, the bridge vanishes there by nonoverlap; if one end is a
selected interval, the other end is not the other selected one, and either meets it (nonoverlap) or misses both and is in `T`, where
`𝓕_T` contains no word. Here the bridge has word size `size i` and ends with `c` and `c + r` sites to their left. -/
theorem bridgeAt_mem_restFree (hj : F.j₀ ≤ j) (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j)))) {i c r : ℕ} (hi : F.j₀ ≤ i)
    (hr : r ∈ F.dist i) (hc : c + wordLen (F.size i) ≤ n) (hc' : c + r + wordLen (F.size i) ≤ n)
    (hne : ¬(i = j ∧ c = a ∧ c + r = b)) (hne' : ¬(i = j ∧ c = b ∧ c + r = a)) :
    bridgeAt n (F.size i) c (c + r) hc hc' ∈ restSubmodule (F.glueFree n j a b) := by
  have hends : Disjoint (block n c (wordLen (F.size i))) (block n (c + r) (wordLen (F.size i))) :=
    block_disjoint_of_le (by have := F.dist_ge hi hr; omega)
  by_cases hmiss : Disjoint (twoBlocks n (F.size i) c (c + r)) (twoBlocks n (F.size j) a b)
  · exact F.mem_restFree_of_supportedIn ha hb hab hmiss (supportedIn_bridgeAt hc hc')
      fun _ _ => commute_wordProjAt_bridgeAt
  refine mem_restSubmodule_of_zero fun σ p => ?_
  by_contra h0
  obtain ⟨-, -, w1, w2, -⟩ := bridgeAt_ne_zero h0
  have wa : HasWord (F.size j) a ha (F.glueFree n j a b p) := ⟨_, window_glueTwo_left ha _⟩
  have wb : HasWord (F.size j) b hb (F.glueFree n j a b p) := ⟨_, window_glueTwo_right hb hab _⟩
  -- each end is disjoint from both selected intervals or equal to one of them
  have h1 : Disjoint (block n c (wordLen (F.size i))) (twoBlocks n (F.size j) a b) ∨ (i = j ∧ (c = a ∨ c = b)) := by
    by_cases e1 : Disjoint (block n c (wordLen (F.size i))) (block n a (wordLen (F.size j)))
    · by_cases e2 : Disjoint (block n c (wordLen (F.size i))) (block n b (wordLen (F.size j)))
      · exact Or.inl (Finset.disjoint_union_right.2 ⟨e1, e2⟩)
      · exact Or.inr ⟨F.size_inj i j hi hj (w1.unique wb e2).1, Or.inr (w1.unique wb e2).2⟩
    · exact Or.inr ⟨F.size_inj i j hi hj (w1.unique wa e1).1, Or.inl (w1.unique wa e1).2⟩
  have h2 : Disjoint (block n (c + r) (wordLen (F.size i))) (twoBlocks n (F.size j) a b) ∨
      (i = j ∧ (c + r = a ∨ c + r = b)) := by
    by_cases e1 : Disjoint (block n (c + r) (wordLen (F.size i))) (block n a (wordLen (F.size j)))
    · by_cases e2 : Disjoint (block n (c + r) (wordLen (F.size i))) (block n b (wordLen (F.size j)))
      · exact Or.inl (Finset.disjoint_union_right.2 ⟨e1, e2⟩)
      · exact Or.inr ⟨F.size_inj i j hi hj (w2.unique wb e2).1, Or.inr (w2.unique wb e2).2⟩
    · exact Or.inr ⟨F.size_inj i j hi hj (w2.unique wa e1).1, Or.inl (w2.unique wa e1).2⟩
  have hr0 : 0 < r := by have := F.dist_ge hi hr; have := F.wordLen_size_ge hi; omega
  rcases h1 with h1 | ⟨rfl, h1⟩
  · rcases h2 with h2 | ⟨rfl, h2⟩
    · exact hmiss (Finset.disjoint_union_left.2 ⟨h1, h2⟩)
    · refine F.glueFree_noWord p hc h1 ⟨r, hr, ?_⟩ w1
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inl h2))
  · rcases h2 with h2 | ⟨-, h2⟩
    · refine F.glueFree_noWord p hc' h2 ⟨r, hr, ?_⟩ w2
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inl (by rw [h1]))
      · exact Or.inr (Or.inr (Or.inr (by rw [h1])))
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · exact hne ⟨rfl, h1, h2⟩
      · exact hne' ⟨rfl, h1, h2⟩
      · omega

end WordFamily

end SpinCorrelations

end
