module

public import SpinCorrelations.Lib.Chain.WellFormed

/-!
# What the Hamiltonian can change (lines 306-311, 1695-1696, 1715-1717)

Every off-diagonal term of `H_n` replaces words by words of the same length on the same intervals. A function of the spin
configuration that does not change if one word is replaced is therefore conserved.
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

/-- `τ` is obtained from `σ` by replacing the word on one block by another word of the same length. -/
def WordMove {n : ℕ} (m a : ℕ) (h : a + wordLen m ≤ n) (σ τ : Config n) : Prop :=
  HasWord m a h σ ∧ HasWord m a h τ ∧ ∀ x, x ∉ block n a (wordLen m) → σ x = τ x

variable {n : ℕ}

theorem WordMove.symm {m a : ℕ} {h : a + wordLen m ≤ n} {σ τ : Config n} (hw : WordMove m a h σ τ) :
    WordMove m a h τ σ := ⟨hw.2.1, hw.1, fun x hx => (hw.2.2 x hx).symm⟩

/-- Replacing a word does not change where words occur. -/
theorem WordMove.hasWord {m a m' a' : ℕ} {h : a + wordLen m ≤ n} {h' : a' + wordLen m' ≤ n} {σ τ : Config n}
    (hw : WordMove m a h σ τ) (h1 : HasWord m' a' h' σ) : HasWord m' a' h' τ := by
  by_cases hd : Disjoint (block n a (wordLen m)) (block n a' (wordLen m'))
  · exact h1.congr fun x hx => hw.2.2 x (Finset.disjoint_right.1 hd hx)
  · obtain ⟨rfl, rfl⟩ := hw.1.unique h1 hd
    exact hw.2.1

theorem WordMove.hasWord_iff {m a m' a' : ℕ} {h : a + wordLen m ≤ n} {h' : a' + wordLen m' ≤ n} {σ τ : Config n}
    (hw : WordMove m a h σ τ) : HasWord m' a' h' σ ↔ HasWord m' a' h' τ := ⟨hw.hasWord, hw.symm.hasWord⟩

/-- The operators whose entries join only configurations with the same value of `c`. -/
def invariantSubmodule {β : Type*} (c : Config n → β) : Submodule ℂ (Op n) where
  carrier := {A | ∀ σ τ, c σ ≠ c τ → A σ τ = 0}
  add_mem' h h' σ τ hc := by rw [Matrix.add_apply, h σ τ hc, h' σ τ hc, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' z _ h σ τ hc := by rw [Matrix.smul_apply, h σ τ hc, smul_zero]

/-- Lines 1695-1696, 1715-1717: for every word family, `H_n` conserves every function of the configuration that does not change
when a word (`m ≥ 8`) is replaced by another one on the same interval. -/
theorem WordFamily.hamiltonian_mem_invariant (F : WordFamily) {β : Type*} {c : Config n → β}
    (hc : ∀ (m a : ℕ) (h : a + wordLen m ≤ n) (σ τ : Config n), 8 ≤ m → WordMove m a h σ τ → c σ = c τ)
    (γ : ℝ) (ω : Disorder n) : hamiltonian F.toW γ ω ∈ invariantSubmodule c := by
  refine F.hamiltonian_mem _ (fun d σ τ hne => ?_) (fun j a h hj σ τ hne => ?_)
    (fun j a r ha hb hj hr σ τ hne => ?_) γ ω
  · exact diagonal_apply_ne _ fun h => hne (congrArg c h)
  · by_contra h0
    exact hne (hc _ a h σ τ (F.size_ge j hj) (wordAt_ne_zero h0))
  · by_contra h0
    obtain ⟨h1, h2, h3, h4, h5⟩ := bridgeAt_ne_zero h0
    have hab : Disjoint (block n a (wordLen (F.size j))) (block n (a + r) (wordLen (F.size j))) :=
      block_disjoint_of_le (by have := F.dist_ge hj hr; omega)
    let ρ : Config n := fun x => if x ∈ block n a (wordLen (F.size j)) then τ x else σ x
    have hρa : HasWord (F.size j) a ha ρ := h3.congr fun x hx => by simp only [ρ, hx, ite_true]
    have hρb : HasWord (F.size j) (a + r) hb ρ := h2.congr fun x hx => by
      simp only [ρ, Finset.disjoint_right.1 hab hx, ite_false]
    refine hne ((hc _ a ha σ ρ (F.size_ge j hj) ⟨h1, hρa, fun x hx => ?_⟩).trans
      (hc _ (a + r) hb ρ τ (F.size_ge j hj) ⟨hρb, h4, fun x hx => ?_⟩))
    · simp only [ρ, hx, ite_false]
    · by_cases hxa : x ∈ block n a (wordLen (F.size j))
      · simp only [ρ, hxa, ite_true]
      · simp only [ρ, hxa, ite_false]
        exact h5 x (by rw [twoBlocks, Finset.mem_union, not_or]; exact ⟨hxa, hx⟩)

/-- A diagonal operator commutes with every operator that conserves its entries. -/
theorem commute_diagonal_of_mem {c : Config n → ℂ} {A : Op n} (hA : A ∈ invariantSubmodule c) :
    Commute (diagonal c) A := by
  rw [commute_iff_eq]
  ext σ τ
  rw [diagonal_mul, mul_diagonal]
  by_cases h : c σ = c τ
  · rw [h, mul_comm]
  · rw [hA σ τ h, mul_zero, zero_mul]

/-- The site `x` is in an interval on which a word `w_m`, `m ≥ 8`, occurs. -/
def InWord (σ : Config n) (x : Fin n) : Prop :=
  ∃ (m a : ℕ) (h : a + wordLen m ≤ n), 8 ≤ m ∧ HasWord m a h σ ∧ x ∈ block n a (wordLen m)

theorem WordMove.inWord_iff {m a : ℕ} {h : a + wordLen m ≤ n} {σ τ : Config n} (hw : WordMove m a h σ τ) (x : Fin n) :
    InWord σ x ↔ InWord τ x := by
  constructor
  · rintro ⟨m', a', h', hm, h1, hx⟩; exact ⟨m', a', h', hm, hw.hasWord h1, hx⟩
  · rintro ⟨m', a', h', hm, h1, hx⟩; exact ⟨m', a', h', hm, hw.symm.hasWord h1, hx⟩

/-- A spin outside the occurring words does not change if a word is replaced. -/
theorem WordMove.apply_eq {m a : ℕ} {h : a + wordLen m ≤ n} {σ τ : Config n} (hm : 8 ≤ m) (hw : WordMove m a h σ τ)
    {x : Fin n} (hx : ¬InWord σ x) : σ x = τ x :=
  hw.2.2 x fun hb => hx ⟨m, a, h, hm, hw.1, hb⟩

/-- A letter of a word at a place without a variable spin does not change if the word is replaced. -/
theorem WordMove.apply_eq_of_fixed {m a : ℕ} {h : a + wordLen m ≤ n} {σ τ : Config n} (hw : WordMove m a h σ τ)
    {x : Fin n} (hx : ¬(a + 5 ≤ (x : ℕ) ∧ (x : ℕ) < a + 4 + 4 * m)) : σ x = τ x := by
  by_cases hb : x ∈ block n a (wordLen m)
  · obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩, -⟩ := hw
    rw [mem_block] at hb
    have e : x = ⟨a + (x - a), by omega⟩ := Fin.ext (by simp only; omega)
    have h1 := congrFun hs ⟨x - a, by omega⟩
    have h2 := congrFun hs' ⟨x - a, by omega⟩
    rw [word_eq_letter] at h1 h2
    simp only [window] at h1 h2
    rw [← e] at h1 h2
    rw [h1, h2]
    exact letter_fixed _ _ (by omega)
  · exact hw.2.2 x hb

/-- Lines 1715-1717, for every word family. The matrices `P_I` and `M_b` are diagonal, so `M_b` preserves the joint
eigenspaces of the `P_I`, which are spanned by the configurations with a given set of occurring words. `H_n` preserves them too: its
entries join only configurations in which the same words' intervals occur (first claim), whose spins agree at every site outside these
intervals (second claim) and at every fixed letter of an occurring word (third claim). -/
theorem WordFamily.hamiltonian_conserves (F : WordFamily) (γ : ℝ) (ω : Disorder n) {σ τ : Config n}
    (h0 : hamiltonian F.toW γ ω σ τ ≠ 0) :
    (∀ (m a : ℕ) (h : a + wordLen m ≤ n), HasWord m a h σ ↔ HasWord m a h τ) ∧
      (∀ x, ¬InWord σ x → σ x = τ x) ∧
        ∀ (m a : ℕ) (h : a + wordLen m ≤ n), 8 ≤ m → HasWord m a h σ → ∀ x ∈ block n a (wordLen m),
          ¬(a + 5 ≤ (x : ℕ) ∧ (x : ℕ) < a + 4 + 4 * m) → σ x = τ x := by
  classical
  refine ⟨fun m a h => ?_, fun x hx => ?_, fun m a h hm hw x hx hf => ?_⟩
  · by_contra hc
    exact h0 (F.hamiltonian_mem_invariant (c := fun σ => HasWord m a h σ)
      (fun _ _ _ _ _ _ hw => propext hw.hasWord_iff) γ ω σ τ fun h => hc (Iff.of_eq h))
  · by_contra hc
    refine h0 (F.hamiltonian_mem_invariant (c := fun σ => if InWord σ x then none else some (σ x))
      (fun m a h σ τ hm hw => ?_) γ ω σ τ fun h => ?_)
    · by_cases h1 : InWord σ x
      · rw [ite_eq_left h1, ite_eq_left ((hw.inWord_iff x).1 h1)]
      · rw [ite_eq_right h1, ite_eq_right fun h => h1 ((hw.inWord_iff x).2 h), hw.apply_eq hm h1]
    · simp only at h
      rw [ite_eq_right hx] at h
      split_ifs at h
      exact hc (Option.some.inj h)
  · by_contra hc
    refine h0 (F.hamiltonian_mem_invariant (c := fun σ => if HasWord m a h σ then some (σ x) else none)
      (fun m' a' h' σ τ hm' hw' => ?_) γ ω σ τ fun h => ?_)
    · by_cases h1 : HasWord m a h σ
      · rw [ite_eq_left h1, ite_eq_left (hw'.hasWord h1)]
        by_cases hd : Disjoint (block n a' (wordLen m')) (block n a (wordLen m))
        · rw [hw'.2.2 x (Finset.disjoint_right.1 hd hx)]
        · obtain ⟨rfl, rfl⟩ := hw'.1.unique h1 hd
          rw [hw'.apply_eq_of_fixed hf]
      · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hw'.symm.hasWord h)]
    · simp only at h
      rw [ite_eq_left hw] at h
      split_ifs at h
      exact hc (Option.some.inj h)

end SpinCorrelations

end
