module

public import SpinCorrelations.Lib.Chain.Magnet
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.PQBasis

/-!
# Real symmetry of the interaction (lines 225, 492-496, 625)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

theorem isRealSymm_iff {ι : Type*} {A : Matrix ι ι ℂ} :
    IsRealSymm A ↔ ∃ B : Matrix ι ι ℝ, Bᵀ = B ∧ A = B.map (fun x => (x : ℂ)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => (A i j).re, ?_, ?_⟩
    · ext i j; exact congrArg Complex.re (congrFun (congrFun h1 i) j)
    · ext i j; exact Complex.ext rfl (h2 i j)
  · rintro ⟨B, h1, rfl⟩
    refine ⟨?_, fun i j => Complex.ofReal_im _⟩
    ext i j; exact congrArg Complex.ofReal (congrFun (congrFun h1 i) j)

namespace IsRealSymm

variable {ι : Type*} {A B : Matrix ι ι ℂ}

theorem add (hA : IsRealSymm A) (hB : IsRealSymm B) : IsRealSymm (A + B) :=
  ⟨by rw [transpose_add, hA.1, hB.1], fun i j => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩

theorem smul (c : ℝ) (hA : IsRealSymm A) : IsRealSymm ((c : ℂ) • A) :=
  ⟨by rw [transpose_smul, hA.1], fun i j => by simp [hA.2]⟩

theorem zero : IsRealSymm (0 : Matrix ι ι ℂ) := ⟨transpose_zero, fun _ _ => rfl⟩

theorem sum {α : Type*} {s : Finset α} {f : α → Matrix ι ι ℂ} (h : ∀ i ∈ s, IsRealSymm (f i)) :
    IsRealSymm (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem diagonal [DecidableEq ι] (d : ι → ℝ) : IsRealSymm (diagonal fun i => (d i : ℂ)) := by
  refine ⟨diagonal_transpose _, fun i j => ?_⟩
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem isHermitian (hA : IsRealSymm A) : A.IsHermitian := by
  ext i j
  rw [conjTranspose_apply, ← congrFun (congrFun hA.1 i) j]
  exact Complex.conj_eq_iff_im.2 (hA.2 j i)

end IsRealSymm

theorem pVec_im (m j : ℕ) (s : SignVec m) : (pVec m j s).im = 0 := by
  simp only [pVec, ket, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul, ← Complex.ofReal_inv]
  split_ifs <;> simp

theorem qVec_im (m j : ℕ) (s : SignVec m) : (qVec m j s).im = 0 := by
  simp only [qVec, ket, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, ← Complex.ofReal_inv]
  split_ifs <;> simp

theorem wordOp_isRealSymm {m : ℕ} {A : Matrix (SignVec m) (SignVec m) ℂ} (hA : IsRealSymm A) :
    IsRealSymm (wordOp A) := by
  constructor
  · ext σ τ
    rw [transpose_apply]
    by_cases h : ∃ s, σ = word s
    · obtain ⟨s, rfl⟩ := h
      by_cases h' : ∃ s, τ = word s
      · obtain ⟨s', rfl⟩ := h'
        rw [wordOp_word, wordOp_word]
        exact congrFun (congrFun hA.1 s) s'
      · rw [wordOp_eq_zero_left _ fun s hs => h' ⟨s, hs⟩, wordOp_eq_zero_right _ fun s hs => h' ⟨s, hs⟩]
    · rw [wordOp_eq_zero_left _ fun s hs => h ⟨s, hs⟩, wordOp_eq_zero_right _ fun s hs => h ⟨s, hs⟩]
  · intro σ τ
    by_cases h : ∃ s, σ = word s
    · obtain ⟨s, rfl⟩ := h
      by_cases h' : ∃ s, τ = word s
      · obtain ⟨s', rfl⟩ := h'
        rw [wordOp_word]; exact hA.2 _ _
      · rw [wordOp_eq_zero_right _ fun s hs => h' ⟨s, hs⟩]; rfl
    · rw [wordOp_eq_zero_left _ fun s hs => h ⟨s, hs⟩]; rfl

theorem placeAt_isRealSymm {n a ℓ : ℕ} (h : a + ℓ ≤ n) {A : Op ℓ} (hA : IsRealSymm A) :
    IsRealSymm (placeAt n a h A) := by
  constructor
  · ext σ τ
    simp only [transpose_apply, placeAt, eq_comm (a := τ _)]
    split_ifs
    · exact congrFun (congrFun hA.1 _) _
    · rfl
  · intro σ τ
    rw [placeAt]
    split_ifs
    · exact hA.2 _ _
    · rfl

theorem omegaSign_im {m : ℕ} (p : SignVec m × SignVec m) : (omegaSign m p).im = 0 := by
  simp only [omegaSign, ← Complex.ofReal_inv, Complex.mul_im, Complex.add_im, pVec_im, qVec_im, Complex.ofReal_im]
  ring

theorem omegaVec_im {m : ℕ} (p : Config (wordLen m) × Config (wordLen m)) : (omegaVec m p).im = 0 := by
  by_cases h : omegaVec m p = 0
  · rw [h]; rfl
  · obtain ⟨⟨s, h1⟩, ⟨s', h2⟩⟩ := omegaVec_ne_zero h
    rw [show p = (word s, word s') from Prod.ext h1 h2, omegaVec_word, omegaSign_im]

theorem bridgeAt_isRealSymm {n m a b : ℕ} (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n) :
    IsRealSymm (bridgeAt n m a b ha hb) := by
  have h : ∀ p, star (omegaVec m p) = omegaVec m p := fun p => Complex.conj_eq_iff_im.2 (omegaVec_im p)
  constructor
  · ext σ τ
    simp only [transpose_apply, bridgeAt, eq_comm (a := τ _), h]
    split_ifs
    · ring
    · rfl
  · intro σ τ
    simp only [bridgeAt, h]
    split_ifs
    · rw [Complex.mul_im, omegaVec_im, omegaVec_im]; ring
    · rfl

/-- The Hamiltonian of every word family is real symmetric. -/
theorem WordFamily.hamiltonian_isRealSymm (F : WordFamily) (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    IsRealSymm (hamiltonian F.toW γ ω) := by
  rw [hamiltonian_eq]
  refine (IsRealSymm.add ?_ (IsRealSymm.sum fun I _ => .smul _ ?_)).add (.sum fun I _ => .smul _ ?_)
  · obtain ⟨d, h⟩ := clOp_isDiagonal γ ω
    rw [h]; exact .diagonal d
  · rcases F.place_wordSum I with h | ⟨j, hj, h, he⟩
    · rw [h]; exact .zero
    · rw [he]; exact placeAt_isRealSymm _ (wordOp_isRealSymm (opV_isRealSymm _))
  · rcases F.place_bridgeSum I with h | ⟨j, r, hj, hr, h, he⟩
    · rw [h]; exact .zero
    · rw [he]; exact bridgeAt_isRealSymm _ _

end SpinCorrelations

end
