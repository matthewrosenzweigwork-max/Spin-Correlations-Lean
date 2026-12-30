module

public import SpinCorrelations.Lib.Chain.Placement
public import SpinCorrelations.Lib.Chain.Letters

/-!
# Operators on the word subspace at one block (lines 596-604, 639-649)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### The matrix of a map of index sets -/

section Inj

variable {ι κ : Type*} [DecidableEq κ]

theorem inj_conjTranspose_mul [Fintype κ] [DecidableEq ι] {f : ι → κ} (hf : Function.Injective f) :
    (inj f)ᴴ * inj f = 1 := by
  ext x y
  simp [inj, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hf.eq_iff, eq_comm]

theorem mul_inj_apply [Fintype κ] (A : Matrix κ κ ℂ) (f : ι → κ) (σ : κ) (x : ι) :
    (A * inj f) σ x = A σ (f x) := by simp [inj, Matrix.mul_apply]

theorem inj_mul_apply [Fintype ι] {f : ι → κ} (hf : Function.Injective f) {μ : Type*} (B : Matrix ι μ ℂ)
    (x : ι) (y : μ) : (inj f * B) (f x) y = B x y := by
  classical simp [inj, Matrix.mul_apply, hf.eq_iff]

theorem inj_mul_apply_eq_zero [Fintype ι] {f : ι → κ} {μ : Type*} (B : Matrix ι μ ℂ) {σ : κ}
    (h : ∀ x, σ ≠ f x) (y : μ) : (inj f * B) σ y = 0 := by simp [inj, Matrix.mul_apply, h]

end Inj

theorem wordIso_eq_inj (m : ℕ) : wordIso m = inj (word (m := m)) := by
  ext σ s; simp [wordIso, inj]

theorem wordIso_isometry (m : ℕ) : (wordIso m)ᴴ * wordIso m = 1 := by
  rw [wordIso_eq_inj]; exact inj_conjTranspose_mul word_injective

section WordOp

variable {m : ℕ} (A B : Matrix (SignVec m) (SignVec m) ℂ)

theorem wordOp_word (s s' : SignVec m) : wordOp A (word s) (word s') = A s s' := by
  simp [wordOp, wordIso, Matrix.mul_apply, conjTranspose_apply, word_injective.eq_iff]

theorem wordOp_eq_zero_left {σ : Config (wordLen m)} (h : ∀ s, σ ≠ word s) (τ) : wordOp A σ τ = 0 := by
  simp [wordOp, wordIso, Matrix.mul_apply, h]

theorem wordOp_eq_zero_right {τ : Config (wordLen m)} (h : ∀ s, τ ≠ word s) (σ) : wordOp A σ τ = 0 := by
  simp [wordOp, wordIso, Matrix.mul_apply, h]

theorem wordOp_mul : wordOp (A * B) = wordOp A * wordOp B := by
  unfold wordOp
  have h : wordIso m * A * (wordIso m)ᴴ * (wordIso m * B * (wordIso m)ᴴ) =
      wordIso m * A * ((wordIso m)ᴴ * wordIso m) * B * (wordIso m)ᴴ := by simp only [Matrix.mul_assoc]
  rw [h, wordIso_isometry, Matrix.mul_one, Matrix.mul_assoc (wordIso m) A B]

theorem wordOp_add : wordOp (A + B) = wordOp A + wordOp B := by
  simp only [wordOp, Matrix.mul_add, Matrix.add_mul]

theorem wordOp_sub : wordOp (A - B) = wordOp A - wordOp B := by
  simp only [wordOp, Matrix.mul_sub, Matrix.sub_mul]

theorem wordOp_smul (c : ℂ) : wordOp (c • A) = c • wordOp A := by
  simp only [wordOp, Matrix.mul_smul, Matrix.smul_mul]

theorem wordOp_zero : wordOp (0 : Matrix (SignVec m) (SignVec m) ℂ) = 0 := by
  simp only [wordOp, Matrix.mul_zero, Matrix.zero_mul]

theorem conjTranspose_wordOp : (wordOp A)ᴴ = wordOp Aᴴ := by
  simp only [wordOp, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem norm_wordIso_le (m : ℕ) : ‖wordIso m‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (wordIso m)
  rw [wordIso_isometry] at h
  have h1 : ‖(1 : Matrix (SignVec m) (SignVec m) ℂ)‖ = 1 := norm_one
  rw [h1] at h
  nlinarith [norm_nonneg (wordIso m)]

theorem norm_wordOp_le : ‖wordOp A‖ ≤ ‖A‖ := by
  have h := norm_wordIso_le m
  calc ‖wordOp A‖ ≤ ‖wordIso m‖ * ‖A‖ * ‖(wordIso m)ᴴ‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by
        rw [l2_opNorm_conjTranspose]
        gcongr
    _ = ‖A‖ := by ring

end WordOp

section WordAt

variable {n m a : ℕ} {h : a + wordLen m ≤ n} (A B : Matrix (SignVec m) (SignVec m) ℂ)

theorem wordAt_mul : wordAt n m a h (A * B) = wordAt n m a h A * wordAt n m a h B := by
  simp only [wordAt, wordOp_mul, placeAt_mul]

theorem wordAt_add : wordAt n m a h (A + B) = wordAt n m a h A + wordAt n m a h B := by
  simp only [wordAt, wordOp_add, placeAt_add]

theorem wordAt_sub : wordAt n m a h (A - B) = wordAt n m a h A - wordAt n m a h B := by
  simp only [wordAt, wordOp_sub, placeAt_sub]

theorem wordAt_smul (c : ℂ) : wordAt n m a h (c • A) = c • wordAt n m a h A := by
  simp only [wordAt, wordOp_smul, placeAt_smul]

theorem wordAt_zero : wordAt n m a h (0 : Matrix (SignVec m) (SignVec m) ℂ) = 0 := by
  simp only [wordAt, wordOp_zero, placeAt_zero]

theorem conjTranspose_wordAt : (wordAt n m a h A)ᴴ = wordAt n m a h Aᴴ := by
  simp only [wordAt, conjTranspose_placeAt, conjTranspose_wordOp]

theorem norm_wordAt_le : ‖wordAt n m a h A‖ ≤ ‖A‖ := by
  rw [wordAt, norm_placeAt]; exact norm_wordOp_le A

theorem supportedIn_wordAt : SupportedIn (block n a (wordLen m)) (wordAt n m a h A) :=
  supportedIn_placeAt h _

variable {A}

/-- The entry between two configurations with words on the block that agree elsewhere. -/
theorem wordAt_apply_word {σ τ : Config n} (hst : ∀ x, x ∉ block n a (wordLen m) → σ x = τ x)
    {s s' : SignVec m} (hs : window a h σ = word s) (hs' : window a h τ = word s') :
    wordAt n m a h A σ τ = A s s' := by
  rw [wordAt, placeAt, ite_eq_left, hs, hs', wordOp_word]
  intro x hx
  exact hst x (by rw [mem_block]; omega)

/-- An entry that is not zero joins two configurations with words on the block that agree elsewhere. -/
theorem wordAt_ne_zero {σ τ : Config n} (hA : wordAt n m a h A σ τ ≠ 0) :
    HasWord m a h σ ∧ HasWord m a h τ ∧ ∀ x, x ∉ block n a (wordLen m) → σ x = τ x := by
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · by_contra hc
    refine hA ?_
    rw [wordAt, placeAt]
    split_ifs
    · exact wordOp_eq_zero_left A (fun s hs => hc ⟨s, hs⟩) _
    · rfl
  · by_contra hc
    refine hA ?_
    rw [wordAt, placeAt]
    split_ifs
    · exact wordOp_eq_zero_right A (fun s hs => hc ⟨s, hs⟩) _
    · rfl
  · by_contra hc
    exact hA ((supportedIn_wordAt A).apply_eq_zero hx hc)

theorem HasWord.congr {σ τ : Config n} (hw : HasWord m a h σ)
    (hst : ∀ x ∈ block n a (wordLen m), σ x = τ x) : HasWord m a h τ := by
  obtain ⟨s, hs⟩ := hw
  refine ⟨s, hs ▸ funext fun i => (hst _ ?_).symm⟩
  rw [mem_block]
  simp only
  omega

open Classical in
/-- Lines 648-649: `P_I` is diagonal in the spin basis, with entry one exactly at the configurations with a
word on `I`; so it commutes with every diagonal operator. -/
theorem wordProjAt_eq_diagonal :
    wordProjAt n m a h = diagonal (fun σ => if HasWord m a h σ then (1 : ℂ) else 0) ∧
      ∀ d : Config n → ℂ, Commute (wordProjAt n m a h) (diagonal d) := by
  have key : wordProjAt n m a h = diagonal (fun σ => if HasWord m a h σ then (1 : ℂ) else 0) := by
    ext σ τ
    rw [wordProjAt_eq]
    by_cases hst : σ = τ
    · subst hst
      rw [diagonal_apply_eq]
      split_ifs with hw
      · obtain ⟨s, hs⟩ := hw
        rw [wordAt_apply_word (fun _ _ => rfl) hs hs, Matrix.one_apply_eq]
      · by_contra hc
        exact hw (wordAt_ne_zero hc).1
    · rw [diagonal_apply_ne _ hst]
      by_contra hc
      obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩, he⟩ := wordAt_ne_zero hc
      rw [wordAt_apply_word he hs hs'] at hc
      have hss : s = s' := by by_contra h'; exact hc (Matrix.one_apply_ne h')
      subst hss
      refine hst (funext fun x => ?_)
      by_cases hx : x ∈ block n a (wordLen m)
      · rw [mem_block] at hx
        have := congrFun (hs.trans hs'.symm) ⟨x - a, by omega⟩
        simp only [window] at this
        have e : (⟨a + (x - a), by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
        rwa [e] at this
      · exact he x hx
  refine ⟨key, fun d => ?_⟩
  rw [key]
  exact commute_diagonal _ _

/-- An operator commutes with `P_I` if its entries join only configurations that both have, or both lack, a word on
`I`. -/
theorem commute_wordProjAt_of {M : Op n}
    (hM : ∀ σ τ, M σ τ ≠ 0 → (HasWord m a h σ ↔ HasWord m a h τ)) : Commute (wordProjAt n m a h) M := by
  classical
  rw [wordProjAt_eq_diagonal.1]
  ext σ τ
  rw [diagonal_mul, mul_diagonal]
  by_cases h0 : M σ τ = 0
  · simp [h0]
  · simp only [hM σ τ h0]; ring

theorem hasWord_iff_of_commute {M : Op n} (hM : Commute (wordProjAt n m a h) M) {σ τ : Config n}
    (h0 : M σ τ ≠ 0) : HasWord m a h σ ↔ HasWord m a h τ := by
  classical
  have := congrFun (congrFun hM.eq σ) τ
  rw [wordProjAt_eq_diagonal.1, diagonal_mul, mul_diagonal, mul_comm] at this
  have := mul_left_cancel₀ h0 this
  by_cases h1 : HasWord m a h σ <;> by_cases h2 : HasWord m a h τ <;> simp [h1, h2] at this ⊢

variable (A)

/-- Lines 639-644: `P_I P_I' = 0`, `P_I V_I' = V_I' P_I = 0` for distinct intersecting word intervals. More
generally the product of any two operators on the word subspaces of such intervals vanishes. -/
theorem wordAt_mul_eq_zero {m' a' : ℕ} {h' : a' + wordLen m' ≤ n} (hne : ¬(m = m' ∧ a = a'))
    (hd : ¬Disjoint (block n a (wordLen m)) (block n a' (wordLen m')))
    (B : Matrix (SignVec m') (SignVec m') ℂ) : wordAt n m a h A * wordAt n m' a' h' B = 0 := by
  ext σ τ
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  by_contra hc
  exact hne ((wordAt_ne_zero (left_ne_zero_of_mul hc)).2.1.unique (wordAt_ne_zero (right_ne_zero_of_mul hc)).1 hd)

end WordAt

end SpinCorrelations

end
