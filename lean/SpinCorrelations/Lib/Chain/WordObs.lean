module

public import SpinCorrelations.Lib.Chain.TwoWord
public import SpinCorrelations.Lib.Chain.CurrentJ
public import SpinCorrelations.Lib.Matrix.Signs
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.OpJ_plus_minus
public import SpinCorrelations.Frozen.A1.OpJ_minus_plus

/-!
# Local observables on the second (and first) variable letter of a word (lines 1426-1434, 1490-1491)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker

/-! ### On sign vectors -/

/-- The sign vector with the second sign reversed. -/
def flipSnd {m : ℕ} (s : SignVec m) : SignVec m := fun i => if (i : ℕ) = 1 then !s i else s i

/-- `J` on the pair `(s_2, -s_2)`: `|s⟩ ↦ ± i |s with s_2 reversed⟩`, the sign is `s_2`. -/
noncomputable def signJ (m : ℕ) : Matrix (SignVec m) (SignVec m) ℂ := fun s s' =>
  if s = flipSnd s' then (if signFun s' 1 then Complex.I else -Complex.I) else 0

/-- `Z_{a_1} Z_{a_2}` on a word: `s_1 s_2`. -/
noncomputable def signZZ (m : ℕ) : Matrix (SignVec m) (SignVec m) ℂ :=
  diagonal fun s => ((spin (signFun s 0) : ℤ) : ℂ) * ((spin (signFun s 1) : ℤ) : ℂ)

variable {m : ℕ}

theorem signJ_mulVec_ket (s : SignVec m) :
    signJ m *ᵥ ket s = (if signFun s 1 then Complex.I else -Complex.I) • ket (flipSnd s) := by
  funext s'
  rw [ket, mulVec_single_one]
  change signJ m s' s = _ * ket (flipSnd s) s'
  rw [signJ, ket, Pi.single_apply]
  split_ifs <;> simp

theorem signZZ_mulVec_ket (s : SignVec m) :
    signZZ m *ᵥ ket s = (((spin (signFun s 0) : ℤ) : ℂ) * ((spin (signFun s 1) : ℤ) : ℂ)) • ket s := by
  funext s'
  rw [signZZ, mulVec_diagonal]
  change _ = _ * ket s s'
  rw [ket, Pi.single_apply]
  split_ifs with h
  · rw [h]
  · simp

theorem flipSnd_signFirst : flipSnd (signFirst m) = signLast m := by
  funext i
  unfold flipSnd signFirst signLast
  split_ifs with h <;> simp [h]

theorem flipSnd_signLast : flipSnd (signLast m) = signFirst m := by
  funext i
  unfold flipSnd signFirst signLast
  split_ifs with h <;> simp [h]

theorem flipSnd_not (s : SignVec m) : flipSnd (fun i => !s i) = fun i => !flipSnd s i := by
  funext i
  unfold flipSnd
  split_ifs <;> rfl

theorem signFun_signFirst (i : ℕ) : signFun (signFirst m) i = true := by
  unfold signFun signFirst; split_ifs <;> rfl

theorem signFun_not {s : SignVec m} {i : ℕ} (hi : i < m) : signFun (fun k => !s k) i = !signFun s i := by
  unfold signFun; rw [dite_eq_left hi, dite_eq_left hi]

theorem signFun_signLast (hm : 2 ≤ m) : signFun (signLast m) 0 = true ∧ signFun (signLast m) 1 = false := by
  unfold signFun signLast
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  exact ⟨rfl, rfl⟩

/-- Lines 1429-1433: `J p_1 = i q_D`, `J q_D = - i p_1`. -/
theorem signJ_mulVec (hm : 2 ≤ m) : signJ m *ᵥ pVec m 1 = Complex.I • qVec m (2 ^ (m - 1)) ∧
    signJ m *ᵥ qVec m (2 ^ (m - 1)) = (-Complex.I) • pVec m 1 := by
  obtain ⟨h1, h2⟩ := signSeq_first_last_aux hm
  have h3 := (signFun_signLast hm).2
  unfold pVec qVec
  rw [h1, h2]
  simp only [mulVec_smul, mulVec_add, mulVec_sub, signJ_mulVec_ket, flipSnd_not, flipSnd_signFirst, flipSnd_signLast,
    signFun_not (show 1 < m by omega), signFun_signFirst, h3, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
    ite_false]
  constructor <;> module

/-- Lines 1490-1491, on sign vectors: `z p_1 = p_1`, `z q_D = -q_D`, since `s_1 s_2 = 1` for `±s^1` and `-1` for `±s^D`. -/
theorem signZZ_mulVec (hm : 2 ≤ m) : signZZ m *ᵥ pVec m 1 = pVec m 1 ∧
    signZZ m *ᵥ qVec m (2 ^ (m - 1)) = -qVec m (2 ^ (m - 1)) := by
  obtain ⟨h1, h2⟩ := signSeq_first_last_aux hm
  obtain ⟨h3, h4⟩ := signFun_signLast hm
  unfold pVec qVec
  rw [h1, h2]
  simp only [mulVec_smul, mulVec_add, mulVec_sub, signZZ_mulVec_ket, signFun_not (show 1 < m by omega),
    signFun_not (show 0 < m by omega), signFun_signFirst, h3, h4, Bool.not_true, Bool.not_false, spin, ite_true,
    Bool.false_eq_true, ite_false]
  constructor <;> (push_cast; module)

/-! ### On words -/

/-- The entries of `J` in the column of two opposite spins. -/
theorem opJ_apply_pair (ρ : Config 2) (b : Bool) :
    opJ ρ ![b, !b] = if ρ = ![!b, b] then (if b then Complex.I else -Complex.I) else 0 := by
  have h1 := congrFun opJ_plus_minus ρ
  have h2 := congrFun opJ_minus_plus ρ
  rw [ket, mulVec_single_one] at h1 h2
  cases b
  · refine (show opJ ρ ![false, true] = _ from h2).trans ?_
    change -Complex.I * ket ![true, false] ρ = _
    rw [ket, Pi.single_apply]
    simp
  · refine (show opJ ρ ![true, false] = _ from h1).trans ?_
    change Complex.I * ket ![false, true] ρ = _
    rw [ket, Pi.single_apply]
    simp

/-- The letters other than the second pair do not depend on the second sign. -/
theorem word_flipSnd (s : SignVec m) {i : Fin (wordLen m)} (h9 : (i : ℕ) ≠ 9) (h10 : (i : ℕ) ≠ 10) :
    word (flipSnd s) i = word s i := by
  rw [word_eq_letter, word_eq_letter]
  have h : ∀ j, j ≠ 1 → signFun (flipSnd s) j = signFun s j := by
    intro j hj
    unfold signFun flipSnd
    split_ifs with h1
    · rfl
    · rfl
  unfold letter
  split_ifs <;> first | rfl | (rw [h _ (by omega)])

theorem word_nine (hm : 2 ≤ m) (s : SignVec m) :
    word s ⟨9, by unfold wordLen; omega⟩ = signFun s 1 ∧ word s ⟨10, by unfold wordLen; omega⟩ = !signFun s 1 := by
  have h := (magnetization_word s).2 ⟨1, by omega⟩
  unfold signFun
  rw [dite_eq_left (by omega)]
  exact h

theorem word_five (hm : 2 ≤ m) (s : SignVec m) : word s ⟨5, by unfold wordLen; omega⟩ = signFun s 0 := by
  have h := ((magnetization_word s).2 ⟨0, by omega⟩).1
  unfold signFun
  rw [dite_eq_left (by omega)]
  exact h

/-- `J` on the second pair of a word acts as `signJ`. -/
theorem placeAt_opJ_mul_wordIso (hm : 2 ≤ m) :
    placeAt (wordLen m) 9 (by unfold wordLen; omega) opJ * wordIso m = wordIso m * signJ m := by
  have hk : wordLen m = 4 * m + 10 := rfl
  rw [wordIso_eq_inj]
  ext σ s
  rw [mul_inj_apply]
  have hw : ∀ s : SignVec m, window 9 (show 9 + 2 ≤ wordLen m by omega) (word s) = ![signFun s 1, !signFun s 1] := by
    intro s
    funext i
    fin_cases i
    · exact (word_nine hm s).1
    · exact (word_nine hm s).2
  have hfl : signFun (flipSnd s) 1 = !signFun s 1 := by
    unfold signFun flipSnd
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    rfl
  by_cases hσ : σ = word (flipSnd s)
  · subst hσ
    rw [inj_mul_apply word_injective, placeAt, ite_eq_left, hw, hw, opJ_apply_pair, signJ, ite_eq_left rfl, hfl, Bool.not_not,
      ite_eq_left rfl]
    intro x hx
    exact word_flipSnd s (by omega) (by omega)
  · have h1 : (inj (word (m := m)) * signJ m) σ s = 0 := by
      by_cases h : ∃ s', σ = word s'
      · obtain ⟨s', rfl⟩ := h
        rw [inj_mul_apply word_injective, signJ, ite_eq_right fun h => hσ (by rw [h])]
      · exact inj_mul_apply_eq_zero _ (fun s' hs' => h ⟨s', hs'⟩) _
    rw [h1, placeAt]
    split_ifs with h
    · rw [hw, opJ_apply_pair]
      refine ite_eq_right fun hc => hσ (funext fun x => ?_)
      by_cases h9 : (x : ℕ) = 9
      · have := congrFun hc 0
        have e : x = ⟨9, by omega⟩ := Fin.ext h9
        rw [e, (word_nine hm _).1, hfl]
        exact this
      · by_cases h10 : (x : ℕ) = 10
        · have := congrFun hc 1
          have e : x = ⟨10, by omega⟩ := Fin.ext h10
          rw [e, (word_nine hm _).2, hfl, Bool.not_not]
          exact this
        · rw [word_flipSnd s h9 h10]
          exact h x (by omega)
    · rfl

/-- `Z_{a_1} Z_{a_2}` acts on a word as `signZZ`. -/
theorem wordZZ_mul_wordIso (hm : 2 ≤ m) : wordZZ m hm * wordIso m = wordIso m * signZZ m := by
  rw [wordIso_eq_inj]
  ext σ s
  have h0 : wordZZ m hm = diagonal fun σ => ((spin (σ ⟨5, by unfold wordLen; omega⟩) : ℤ) : ℂ) *
      ((spin (σ ⟨9, by unfold wordLen; omega⟩) : ℤ) : ℂ) := by
    unfold wordZZ pauliZ
    rw [diagonal_mul_diagonal]
  rw [h0, signZZ, mul_diagonal, diagonal_mul]
  unfold inj
  split_ifs with h
  · subst h
    rw [word_five hm, (word_nine hm s).1]
    ring
  · ring

/-- `J` on the second pair of the word interval with `a` sites to its left, restricted to the words. -/
theorem opJAt_mul_wordProjAt (hm : 2 ≤ m) {n a : ℕ} (h : a + wordLen m ≤ n) :
    opJAt n (a + 9) (by unfold wordLen at h; omega) * wordProjAt n m a h = wordAt n m a h (signJ m) := by
  rw [wordProjAt_eq, wordAt, wordAt, opJAt, ← placeAt_placeAt h (show 9 + 2 ≤ wordLen m by unfold wordLen; omega) opJ,
    ← placeAt_mul]
  congr 1
  unfold wordOp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, placeAt_opJ_mul_wordIso hm, Matrix.mul_one]

namespace WordFamily

variable (F : WordFamily) {n j a b : ℕ}

theorem wordProjAt_mul_inj_glueFree (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j)))) :
    wordProjAt n (F.size j) a ha * inj (F.glueFree n j a b) = inj (F.glueFree n j a b) ∧
      wordProjAt n (F.size j) b hb * inj (F.glueFree n j a b) = inj (F.glueFree n j a b) := by
  classical
  constructor
  · ext σ p
    rw [wordProjAt_eq_diagonal.1, diagonal_mul]
    unfold inj
    split_ifs with h1 h2 h2
    · exact one_mul _
    · exact mul_zero _
    · exact absurd (h2 ▸ ⟨_, window_glueTwo_left ha _⟩) h1
    · exact mul_zero _
  · ext σ p
    rw [wordProjAt_eq_diagonal.1, diagonal_mul]
    unfold inj
    split_ifs with h1 h2 h2
    · exact one_mul _
    · exact mul_zero _
    · exact absurd (h2 ▸ ⟨_, window_glueTwo_right hb hab _⟩) h1
    · exact mul_zero _

/-- Lines 1426-1434, for every word family: on two words with `a` and `b` sites to their left the operators `J` at the sites `a + 9`
and `b + 9` (the sites `x`, `x + r` of the paper for `a = x - 10`, `b = a + r`) act on the pairs `(s_2, -s_2)`, through `signJ` on the first and on the
second factor, and `J p_1 = i q_D`, `J q_D = - i p_1`. -/
theorem opJAt_mul_inj_glueFree (hj : F.j₀ ≤ j) (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n)
    (hab : Disjoint (block n a (wordLen (F.size j))) (block n b (wordLen (F.size j)))) :
    opJAt n (a + 9) (by have := F.size_ge j hj; unfold wordLen at ha; omega) * inj (F.glueFree n j a b) =
        inj (F.glueFree n j a b) * ((signJ (F.size j) ⊗ₖ 1) ⊗ₖ 1) ∧
      opJAt n (b + 9) (by have := F.size_ge j hj; unfold wordLen at hb; omega) * inj (F.glueFree n j a b) =
        inj (F.glueFree n j a b) * ((1 ⊗ₖ signJ (F.size j)) ⊗ₖ 1) ∧
      signJ (F.size j) *ᵥ pVec (F.size j) 1 = Complex.I • qVec (F.size j) (2 ^ (F.size j - 1)) ∧
      signJ (F.size j) *ᵥ qVec (F.size j) (2 ^ (F.size j - 1)) = (-Complex.I) • pVec (F.size j) 1 := by
  have hm : 2 ≤ F.size j := by have := F.size_ge j hj; omega
  obtain ⟨h1, h2⟩ := F.wordProjAt_mul_inj_glueFree ha hb hab
  refine ⟨?_, ?_, signJ_mulVec hm⟩
  · conv_lhs => rw [← h1, ← Matrix.mul_assoc, opJAt_mul_wordProjAt hm ha]
    exact F.wordAt_left_mul_inj ha hb hab _
  · conv_lhs => rw [← h2, ← Matrix.mul_assoc, opJAt_mul_wordProjAt hm hb]
    exact F.wordAt_right_mul_inj ha hb hab _

end WordFamily

end SpinCorrelations

end
