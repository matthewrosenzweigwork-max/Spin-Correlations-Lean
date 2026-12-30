module

public import SpinCorrelations.Lib.Chain.WordFamily
public import SpinCorrelations.Definitions

/-!
# Configurations glued from words and a rest

Words on designated blocks and the spins on the remaining sites determine a configuration. The matrix `inj ι` of the
resulting injection of index sets identifies `𝓚_m ⊗ 𝓗_rest` (or `𝓚_m ⊗ 𝓚_m ⊗ 𝓗_rest`) with a subspace of the
space of the chain. They are helpers for the steps of Sections 2.4 and 4 of the paper.
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

/-- `A` on `𝓚_m`, extended by zero, on the word interval with `a` sites to its left, tensored with the identity.
`wordProjAt` is the case `A = 1` and `wordVAt` the case `A = opV m`. -/
noncomputable def wordAt (n m a : ℕ) (h : a + wordLen m ≤ n) (A : Matrix (SignVec m) (SignVec m) ℂ) : Op n :=
  placeAt n a h (wordOp A)

theorem wordProjAt_eq (n m a : ℕ) (h : a + wordLen m ≤ n) : wordProjAt n m a h = wordAt n m a h 1 := rfl

/-- `V_I` is the operator `V` of (2.3) placed on the word interval `I` (lines 603-604). -/
theorem wordVAt_eq (n m a : ℕ) (h : a + wordLen m ≤ n) : wordVAt n m a h = wordAt n m a h (opV m) := rfl

/-- The configuration `σ` has a word `w_m(s)` on the block of `k_m` sites with `a` sites to its left. -/
def HasWord {n : ℕ} (m a : ℕ) (h : a + wordLen m ≤ n) (σ : Config n) : Prop := ∃ s, window a h σ = word s

/-- The sites with values `a, …, a + ℓ - 1`. -/
def block (n a ℓ : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => a ≤ (x : ℕ) ∧ (x : ℕ) < a + ℓ

@[simp] theorem mem_block {n a ℓ : ℕ} {x : Fin n} : x ∈ block n a ℓ ↔ a ≤ (x : ℕ) ∧ (x : ℕ) < a + ℓ := by
  simp [block]

/-- The spins on the sites outside `S`. -/
abbrev RestConfig {n : ℕ} (S : Finset (Fin n)) : Type := {x : Fin n // x ∉ S} → Bool

/-- The configuration equal to `p` on `S` and to `ρ` outside `S`. -/
def glue {n : ℕ} (S : Finset (Fin n)) (p : Config n) (ρ : RestConfig S) : Config n :=
  fun x => if h : x ∈ S then p x else ρ ⟨x, h⟩

/-- The magnetization of the spins outside `S`. -/
def restMag {n : ℕ} {S : Finset (Fin n)} (ρ : RestConfig S) : ℤ := ∑ x, spin (ρ x)

/-- The word `w_m(s)` on the block with `a` sites to its left; the value outside the block is not used. -/
def wordPattern (n : ℕ) {m : ℕ} (a : ℕ) (s : SignVec m) : Config n :=
  fun x => if h : a ≤ (x : ℕ) ∧ (x : ℕ) < a + wordLen m then word s ⟨x - a, by omega⟩ else false

/-- One word: `|w_m(s)⟩ ⊗ |ρ⟩`. -/
def glueWord (n m a : ℕ) (p : SignVec m × RestConfig (block n a (wordLen m))) : Config n :=
  glue _ (wordPattern n a p.1) p.2

/-- The sites of two word blocks, with `a` and `b` sites to their left. -/
def twoBlocks (n m a b : ℕ) : Finset (Fin n) := block n a (wordLen m) ∪ block n b (wordLen m)

/-- Two words: `|w_m(s)⟩ ⊗ |w_m(s')⟩ ⊗ |ρ⟩`, `s` on the block at `a`, `s'` on the block at `b`. -/
def glueTwo (n m a b : ℕ) (p : (SignVec m × SignVec m) × RestConfig (twoBlocks n m a b)) : Config n :=
  glue _ (fun x => if x ∈ block n a (wordLen m) then wordPattern n a p.1.1 x else wordPattern n b p.1.2 x) p.2

/-- The matrix `∑_x |ι x⟩⟨x|` of a map of index sets; an isometry if `ι` is injective. -/
def inj {ι κ : Type*} [DecidableEq κ] (f : ι → κ) : Matrix κ ι ℂ := fun σ x => if σ = f x then 1 else 0

/-- `Ω_m = (p_1 ⊗ p_1 + q_D ⊗ q_D)/√2` on pairs of sign vectors (lines 610-613). -/
noncomputable def omegaSign (m : ℕ) : SignVec m × SignVec m → ℂ := fun s =>
  ((√2 : ℝ) : ℂ)⁻¹ * (pVec m 1 s.1 * pVec m 1 s.2 +
    qVec m (2 ^ (m - 1)) s.1 * qVec m (2 ^ (m - 1)) s.2)

namespace WordFamily

/-- `t` of (2.16), lines 674-677, 1779: `t = γ^k w_k ξ_I`, `k = k_m`, for the word interval with `a` sites to its
left. For `mainW` and `agreeW` the weight is one. -/
noncomputable def wordT (F : WordFamily) {n : ℕ} (γ : ℝ) (ω : Disorder n) (j a : ℕ)
    (h : a + wordLen (F.size j) ≤ n) : ℝ :=
  γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j)) * wordAmplitude ω (F.size j) a h

/-- `u`, lines 1326-1328, 1792: `u = γ^(k+r) b_(k+r) ξ_F` for the interval `F` of `k + r` sites with `a` sites to its
left, `b` the bridge weight (`λ`, or `λ w_(k+r)`). -/
noncomputable def bridgeU (F : WordFamily) {n : ℕ} (γ : ℝ) (ω : Disorder n) (j a r : ℕ)
    (h : a + (wordLen (F.size j) + r) ≤ n) : ℝ :=
  γ ^ (wordLen (F.size j) + r) * F.bridgeWt (wordLen (F.size j) + r) *
    amplitude ω (Interval.ofStartLen a (wordLen (F.size j) + r) (by unfold wordLen; omega) h)

/-- `𝓕_T` in the spin basis, lines 1286-1296: the rest configurations without a word (of size `size j`) on any block
that is disjoint from the two selected blocks and starts at a bridge distance from one of them. -/
def FreeRest (F : WordFamily) (n j a b : ℕ) : Type :=
  {ρ : RestConfig (twoBlocks n (F.size j) a b) //
    ∀ (c : ℕ) (hc : c + wordLen (F.size j) ≤ n),
      Disjoint (block n c (wordLen (F.size j))) (twoBlocks n (F.size j) a b) →
      (∃ r ∈ F.dist j, c + r = a ∨ a + r = c ∨ c + r = b ∨ b + r = c) →
      ¬HasWord (F.size j) c hc (glue _ (fun _ => false) ρ)}

noncomputable instance (F : WordFamily) (n j a b : ℕ) : Fintype (F.FreeRest n j a b) := by
  classical exact Subtype.fintype _

noncomputable instance (F : WordFamily) (n j a b : ℕ) : DecidableEq (F.FreeRest n j a b) := by
  classical exact Subtype.instDecidableEq

/-- Two words and a rest configuration in `𝓕_T`. -/
def glueFree (F : WordFamily) (n j a b : ℕ)
    (p : (SignVec (F.size j) × SignVec (F.size j)) × F.FreeRest n j a b) : Config n :=
  glueTwo n (F.size j) a b (p.1, p.2.1)

end WordFamily

end SpinCorrelations

end
