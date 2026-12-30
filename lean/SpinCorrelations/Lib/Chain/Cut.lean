module

public import SpinCorrelations.Lib.Chain.Memory
public import SpinCorrelations.Lib.Chain.Energy
public import SpinCorrelations.Lib.Rot.CovBasic
public import SpinCorrelations.Definitions

/-! # Magnetization transferred across a cut (lines 1715-1730), for every word family -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The partial sums of the difference of two words: every whole pair contributes zero, and a pair split by the cut contributes the
difference of its first letters (lines 1717-1720). -/
theorem sum_letter_sub (m : ℕ) (t t' : ℕ → Bool) (i : ℕ) :
    ∑ k ∈ Finset.range i, ((spin (letter m t k) : ℝ) - spin (letter m t' k)) =
      if 6 ≤ i ∧ i < 4 * m + 6 ∧ i % 4 = 2 then (spin (letter m t (i - 1)) : ℝ) - spin (letter m t' (i - 1)) else 0 := by
  have hneg : ∀ (t : ℕ → Bool) (i : ℕ), 6 ≤ i → i < 4 * m + 6 → i % 4 = 2 →
      (spin (letter m t i) : ℝ) = -spin (letter m t (i - 1)) := by
    intro t i h1 h2 h3
    have e1 : letter m t i = !t ((i - 5) / 4) := by
      unfold letter
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left h3]
    have e2 : letter m t (i - 1) = t ((i - 5) / 4) := by
      unfold letter
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      congr 1; omega
    rw [e1, e2]
    cases t ((i - 5) / 4) <;> simp [spin]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : 6 ≤ i ∧ i < 4 * m + 6 ∧ i % 4 = 2
    · rw [ite_eq_left h1, ite_eq_right (by omega), hneg t i h1.1 h1.2.1 h1.2.2, hneg t' i h1.1 h1.2.1 h1.2.2]
      ring
    · rw [ite_eq_right h1, zero_add]
      by_cases h2 : 6 ≤ i + 1 ∧ i + 1 < 4 * m + 6 ∧ (i + 1) % 4 = 2
      · rw [ite_eq_left h2, Nat.add_sub_cancel]
      · rw [ite_eq_right h2]
        have h3 : letter m t i = letter m t' i := by
          by_cases h4 : i < 5 ∨ 4 * m + 4 ≤ i
          · exact letter_fixed t t' h4
          · by_cases h5 : i % 4 = 0
            · rw [letter_zero_mod h5 (by omega), letter_zero_mod h5 (by omega)]
            · rw [letter_three_mod (by omega) (by omega), letter_three_mod (by omega) (by omega)]
        rw [h3, sub_self]

variable {n : ℕ}

/-- The magnetization of the first `b` sites. -/
noncomputable def leftMag (b : ℕ) (σ : Config n) : ℝ := ∑ x ∈ Finset.range b, spinN σ x

/-- The cut after `b` sites splits a pair of an occurring word: the pair has `b - 1` sites to its left. -/
def SplitAt (b : ℕ) (σ : Config n) : Prop :=
  ∃ (m a : ℕ) (h : a + wordLen m ≤ n), 8 ≤ m ∧ HasWord m a h σ ∧ ∃ j < m, a + 6 + 4 * j = b

theorem WordMove.splitAt_iff {m a : ℕ} {h : a + wordLen m ≤ n} {σ τ : Config n} (hw : WordMove m a h σ τ) (b : ℕ) :
    SplitAt b σ ↔ SplitAt b τ := by
  constructor
  · rintro ⟨m', a', h', hm, h1, hx⟩; exact ⟨m', a', h', hm, hw.hasWord h1, hx⟩
  · rintro ⟨m', a', h', hm, h1, hx⟩; exact ⟨m', a', h', hm, hw.symm.hasWord h1, hx⟩

/-- If one word is replaced, the magnetization to the left of the cut changes only if a pair of this word is split, and then by the change of
the first spin of this pair (lines 1717-1720). -/
theorem WordMove.leftMag_sub {m a : ℕ} {h : a + wordLen m ≤ n} {σ τ : Config n} (hw : WordMove m a h σ τ) (b : ℕ) :
    ((∃ j < m, a + 6 + 4 * j = b) ∧ leftMag b σ - leftMag b τ = spinN σ (b - 1) - spinN τ (b - 1)) ∨
      ((¬∃ j < m, a + 6 + 4 * j = b) ∧ leftMag b σ - leftMag b τ = 0) := by
  have hk : wordLen m = 4 * m + 10 := rfl
  obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩, ho⟩ := hw
  have hout : ∀ x, ¬(a ≤ x ∧ x < a + wordLen m) → spinN σ x - spinN τ x = 0 := by
    intro x hx
    rw [sub_eq_zero]
    exact spinN_congr fun hx' => ho _ (by rw [mem_block]; exact hx)
  have hin : ∀ i, i < wordLen m → spinN σ (a + i) - spinN τ (a + i) =
      (spin (letter m (signFun s) i) : ℝ) - spin (letter m (signFun s') i) := by
    intro i hi
    rw [spinN_word hs hi, spinN_word hs' hi]
  have hpart : ∀ i, i ≤ wordLen m → ∑ x ∈ Finset.range (a + i), (spinN σ x - spinN τ x) =
      if 6 ≤ i ∧ i < 4 * m + 6 ∧ i % 4 = 2 then
        (spin (letter m (signFun s) (i - 1)) : ℝ) - spin (letter m (signFun s') (i - 1)) else 0 := by
    intro i hi
    rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range a), zero_add, ← sum_letter_sub]
    · exact Finset.sum_congr rfl fun k hk' => hin k (by have := Finset.mem_range.1 hk'; omega)
    · intro x hx
      exact hout x (by have := Finset.mem_range.1 hx; omega)
  unfold leftMag
  rw [← Finset.sum_sub_distrib]
  by_cases h1 : a ≤ b
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    by_cases h2 : i ≤ wordLen m
    · rw [hpart i h2]
      by_cases h3 : 6 ≤ i ∧ i < 4 * m + 6 ∧ i % 4 = 2
      · refine Or.inl ⟨⟨(i - 6) / 4, by omega, by omega⟩, ?_⟩
        rw [ite_eq_left h3, ← hin (i - 1) (by omega), show a + (i - 1) = a + i - 1 by omega]
      · exact Or.inr ⟨fun ⟨j, hj, he⟩ => h3 (by omega), ite_eq_right h3⟩
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 h2).le
      refine Or.inr ⟨fun ⟨j, hj, he⟩ => by omega, ?_⟩
      rw [← add_assoc, Finset.sum_range_add, hpart _ le_rfl, ite_eq_right (by omega), zero_add]
      exact Finset.sum_eq_zero fun k _ => hout _ (by omega)
  · refine Or.inr ⟨fun ⟨j, hj, he⟩ => by omega, Finset.sum_eq_zero fun x hx => hout x ?_⟩
    have := Finset.mem_range.1 hx
    omega

open Classical in
/-- The part of `M_b` that can change: the first spin of the split pair, if there is one. -/
noncomputable def splitSpin (b : ℕ) (σ : Config n) : ℝ := if SplitAt b σ then spinN σ (b - 1) else 0

/-- Lines 1717-1720, for the configurations joined by `H_n`: `M_b` minus the first spin of the pair split by the cut (zero if no
pair is split) is constant when a word is replaced, so it is constant on every joint eigenspace of the word projections; at most one
pair is split, since the words of a configuration are disjoint. -/
theorem WordMove.leftMag_sub_splitSpin {m a : ℕ} {h : a + wordLen m ≤ n} {σ τ : Config n} (hm : 8 ≤ m)
    (hw : WordMove m a h σ τ) (b : ℕ) : leftMag b σ - splitSpin b σ = leftMag b τ - splitSpin b τ := by
  classical
  unfold splitSpin
  rcases hw.leftMag_sub b with ⟨hj, hd⟩ | ⟨hj, hd⟩
  · have h1 : SplitAt b σ := ⟨m, a, h, hm, hw.1, hj⟩
    rw [ite_eq_left h1, ite_eq_left ((hw.splitAt_iff b).1 h1)]
    linarith
  · by_cases h1 : SplitAt b σ
    · rw [ite_eq_left h1, ite_eq_left ((hw.splitAt_iff b).1 h1)]
      obtain ⟨m', a', h', hm', hw', j', hj', he⟩ := h1
      have hk' : wordLen m' = 4 * m' + 10 := rfl
      have h2 : spinN σ (b - 1) = spinN τ (b - 1) := by
        refine spinN_congr fun hx => hw.2.2 _ fun hb => hj ?_
        obtain ⟨rfl, rfl⟩ := hw.1.unique hw' (Finset.not_disjoint_iff.2 ⟨_, hb, by
          rw [mem_block]; simp only; omega⟩)
        exact ⟨j', hj', he⟩
      linarith
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 ((hw.splitAt_iff b).2 h)]
      linarith

theorem abs_splitSpin_le (b : ℕ) (σ : Config n) : |splitSpin b σ| ≤ 1 := by
  unfold splitSpin spinN
  split_ifs with h1 h2
  · cases σ ⟨b - 1, h2⟩ <;> simp [spin]
  · simp
  · simp

theorem leftZ_eq_diagonal {b : ℕ} (hb : b ≤ n) : leftZ n b = diagonal fun σ => (leftMag b σ : ℂ) := by
  have h1 : ∀ σ : Config n, leftMag b σ = ∑ x : Fin n with x.val < b, (spin (σ x) : ℝ) := by
    intro σ
    symm
    refine Finset.sum_bij (fun x _ => (x : ℕ)) (fun x hx => ?_) (fun x _ y _ hxy => Fin.ext hxy) (fun x hx => ?_)
      fun x _ => ?_
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
    · have := Finset.mem_range.1 hx
      exact ⟨⟨x, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩, rfl⟩
    · rw [spinN, dite_eq_left x.2]
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp [leftZ, pauliZ, Matrix.sum_apply, h1]
  · simp [leftZ, pauliZ, Matrix.sum_apply, h]

/-- Lines 1720-1725, for every word family, for all joint eigenspaces at once: `M_b = C + S`, `C` conserved and `S` the first spin of the
split pair (zero on the spaces without a split pair), so `τ_t(M_b) - M_b = τ_t(S) - S`, of norm at most `2 ‖S‖ ≤ 2`. Since `C` and `S` are
operators on the whole space, no maximum over the eigenspaces is needed. -/
theorem cut_family (F : WordFamily) (γ : ℝ) (ω : Disorder n) (t : ℝ) {b : ℕ} (hb : b ≤ n) :
    ∃ S : Op n, ‖S‖ ≤ 1 ∧ heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b =
        heisenberg (hamiltonian F.toW γ ω) t S - S ∧
      ‖heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b‖ ≤ 2 := by
  have hH : (hamiltonian F.toW γ ω).IsHermitian := (F.hamiltonian_isRealSymm γ ω).isHermitian
  let C : Op n := diagonal fun σ => ((leftMag b σ - splitSpin b σ : ℝ) : ℂ)
  let S : Op n := diagonal fun σ => (splitSpin b σ : ℂ)
  have hC : Commute C (hamiltonian F.toW γ ω) :=
    commute_diagonal_of_mem (F.hamiltonian_mem_invariant
      (fun m a h σ τ hm hw => congrArg _ (hw.leftMag_sub_splitSpin hm b)) γ ω)
  have hS : ‖S‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro σ
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_splitSpin_le b σ
  have hM : leftZ n b = C + S := by
    rw [leftZ_eq_diagonal hb, diagonal_add]
    congr 1
    funext σ
    push_cast
    ring
  have h1 : heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b =
      heisenberg (hamiltonian F.toW γ ω) t S - S := by
    rw [hM, heisenberg_add, heisenberg_of_commute hC]
    abel
  refine ⟨S, hS, h1, ?_⟩
  rw [h1]
  calc _ ≤ ‖heisenberg (hamiltonian F.toW γ ω) t S‖ + ‖S‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add ((norm_heisenberg_le hH t S).trans hS) hS
    _ = 2 := by norm_num

/-- Lines 1727-1730: if `H` conserves the total magnetization, then `τ_t(N_R) - N_R = -(1/2)(τ_t(M_b) - M_b)`; so a bound `2` for the
cut gives the bound `1` for the transferred charge. -/
theorem charge_of_cut {H : Op n} (hM : PreservesMagnetization H) {b : ℕ}
    (hcut : ∀ t : ℝ, ‖heisenberg H t (leftZ n b) - leftZ n b‖ ≤ 2) :
    (∀ t : ℝ, heisenberg H t (rightCharge n b) - rightCharge n b =
        (-(1 / 2) : ℂ) • (heisenberg H t (leftZ n b) - leftZ n b)) ∧
      maxChargeTransfer H b ≤ 1 ∧ ∀ t : ℝ, ‖heisenberg H t (rightCharge n b) - rightCharge n b‖ ≤ 1 := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, rightCharge n b = c • (1 : Op n) + (1 / 2 : ℂ) • totalZ n - (1 / 2 : ℂ) • leftZ n b := by
    refine ⟨(1 / 2) * ((Finset.univ.filter fun x : Fin n => b ≤ x.val).card : ℂ), ?_⟩
    have h1 : totalZ n = ∑ x : Fin n with b ≤ x.val, pauliZ x + leftZ n b := by
      unfold totalZ leftZ
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun x : Fin n => b ≤ x.val]
      simp only [not_le]
    rw [h1, rightCharge]
    simp only [smul_add, Finset.sum_add_distrib, Finset.sum_const, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    rw [mul_comm (1 / 2 : ℂ)]
    abel
  have h1 : ∀ t : ℝ, heisenberg H t (rightCharge n b) - rightCharge n b =
      (-(1 / 2) : ℂ) • (heisenberg H t (leftZ n b) - leftZ n b) := by
    intro t
    have hone : heisenberg H t (1 : Op n) = 1 := heisenberg_of_commute (Commute.one_left _) t
    have htot : heisenberg H t (totalZ n) = totalZ n := heisenberg_of_commute (Commute.symm hM) t
    rw [hc, heisenberg_sub, heisenberg_add, heisenberg_smul, heisenberg_smul, heisenberg_smul, hone, htot]
    module
  have h2 : ∀ t : ℝ, ‖heisenberg H t (rightCharge n b) - rightCharge n b‖ ≤ 1 := by
    intro t
    rw [h1, norm_smul]
    have : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    linarith [hcut t]
  refine ⟨h1, ?_, h2⟩
  unfold maxChargeTransfer
  refine iSup_le fun t => iSup_le fun ψ => ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ((norm_braket_mulVec_le _ _ _).trans ?_)
  rw [norm_toLp_of_unit ψ.2, mul_one, mul_one]
  exact h2 t

end SpinCorrelations

end
