module

public import SpinCorrelations.Lib.Chain.Terms
public import SpinCorrelations.Definitions

/-!
# The magnetization of glued configurations; the interaction preserves it (lines 583-585, 625-626)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

theorem totalZ_eq_diagonal (n : ℕ) : totalZ n = diagonal fun σ => ((magnetization σ : ℤ) : ℂ) := by
  ext σ τ
  by_cases h : σ = τ
  · subst h; simp [totalZ, pauliZ, Matrix.sum_apply, magnetization]
  · simp [totalZ, pauliZ, Matrix.sum_apply, h]

/-- An operator preserves the magnetization exactly if its entries join configurations of equal magnetization. -/
theorem preservesMagnetization_iff {n : ℕ} {A : Op n} :
    PreservesMagnetization A ↔ ∀ σ τ, A σ τ ≠ 0 → magnetization σ = magnetization τ := by
  unfold PreservesMagnetization
  rw [commute_iff_eq, totalZ_eq_diagonal]
  constructor
  · intro h σ τ h0
    have := congrFun (congrFun h σ) τ
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    exact_mod_cast (mul_right_cancel₀ h0 this).symm
  · intro h
    ext σ τ
    rw [mul_diagonal, diagonal_mul, mul_comm]
    by_cases h0 : A σ τ = 0
    · simp [h0]
    · rw [h σ τ h0]

/-- The magnetization is the sum over a block and over the other sites. -/
theorem magnetization_split {n a ℓ : ℕ} (h : a + ℓ ≤ n) (σ : Config n) :
    magnetization σ = magnetization (window a h σ) + ∑ x ∈ (block n a ℓ)ᶜ, spin (σ x) := by
  unfold magnetization
  rw [← Finset.sum_add_sum_compl (block n a ℓ)]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => (⟨a + i, by omega⟩ : Fin n)) (fun i _ => ?_) (fun i _ j _ hij => ?_)
    (fun x hx => ?_) (fun i _ => rfl)
  · rw [mem_block]; simp only; omega
  · have := congrArg Fin.val hij
    exact Fin.ext (by simp only at this; omega)
  · rw [mem_block] at hx
    exact ⟨⟨x - a, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩

theorem magnetization_eq_of_hasWord {n m a : ℕ} {h : a + wordLen m ≤ n} {σ : Config n} (hw : HasWord m a h σ) :
    magnetization σ = ∑ x ∈ (block n a (wordLen m))ᶜ, spin (σ x) := by
  obtain ⟨s, hs⟩ := hw
  rw [magnetization_split h, hs, (magnetization_word s).1, zero_add]

/-- Every operator on the word subspace of a block preserves the magnetization, since every word is neutral. -/
theorem wordAt_preservesMagnetization {n m a : ℕ} (h : a + wordLen m ≤ n)
    (A : Matrix (SignVec m) (SignVec m) ℂ) : PreservesMagnetization (wordAt n m a h A) := by
  refine preservesMagnetization_iff.2 fun σ τ h0 => ?_
  obtain ⟨h1, h2, h3⟩ := wordAt_ne_zero h0
  rw [magnetization_eq_of_hasWord h1, magnetization_eq_of_hasWord h2]
  exact Finset.sum_congr rfl fun x hx => by rw [h3 x (Finset.mem_compl.1 hx)]

/-- Every bridge between disjoint blocks preserves the magnetization. -/
theorem bridgeAt_preservesMagnetization {n m a b : ℕ} (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n)
    (hab : Disjoint (block n a (wordLen m)) (block n b (wordLen m))) :
    PreservesMagnetization (bridgeAt n m a b ha hb) := by
  refine preservesMagnetization_iff.2 fun σ τ h0 => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := bridgeAt_ne_zero h0
  -- replace the word on the first block, then the word on the second one
  let ρ : Config n := fun x => if x ∈ block n a (wordLen m) then τ x else σ x
  have hρa : HasWord m a ha ρ := h3.congr fun x hx => by simp only [ρ, hx, ite_true]
  have hρb : HasWord m b hb ρ := h2.congr fun x hx => by
    simp only [ρ, Finset.disjoint_right.1 hab hx, ite_false]
  have e1 : magnetization σ = magnetization ρ := by
    rw [magnetization_eq_of_hasWord h1, magnetization_eq_of_hasWord hρa]
    exact Finset.sum_congr rfl fun x hx => by simp only [ρ, Finset.mem_compl.1 hx, ite_false]
  rw [e1, magnetization_eq_of_hasWord hρb, magnetization_eq_of_hasWord h4]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hxa : x ∈ block n a (wordLen m)
  · simp only [ρ, hxa, ite_true]
  · simp only [ρ, hxa, ite_false]
    rw [h5 x]
    rw [twoBlocks, Finset.mem_union, not_or]
    exact ⟨hxa, Finset.mem_compl.1 hx⟩

theorem block_disjoint_of_le {n a b ℓ k : ℕ} (h : a + ℓ ≤ b) : Disjoint (block n a ℓ) (block n b k) :=
  Finset.disjoint_left.2 fun x hx hx' => by rw [mem_block] at hx hx'; omega

/-- The operators that preserve the magnetization. -/
def magSubmodule (n : ℕ) : Submodule ℂ (Op n) where
  carrier := {A | PreservesMagnetization A}
  add_mem' h h' := Commute.add_left h h'
  zero_mem' := Commute.zero_left _
  smul_mem' c _ h := Commute.smul_left h c

/-- The Hamiltonian of every word family preserves the magnetization. -/
theorem WordFamily.hamiltonian_preservesMagnetization (F : WordFamily) (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    PreservesMagnetization (hamiltonian F.toW γ ω) :=
  F.hamiltonian_mem (magSubmodule n)
    (fun d => by
      change Commute (diagonal d) (totalZ n)
      rw [totalZ_eq_diagonal]
      exact commute_diagonal _ _)
    (fun _ _ h _ => wordAt_preservesMagnetization h _)
    (fun _ _ _ ha hb hj hr => bridgeAt_preservesMagnetization ha hb
      (block_disjoint_of_le (by have := F.dist_ge hj hr; omega))) γ ω

end SpinCorrelations

end
