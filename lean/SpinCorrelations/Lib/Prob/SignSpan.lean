module

public import SpinCorrelations.Lib.Matrix.Signs
public import SpinCorrelations.Definitions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Sign vectors in subspaces, and the greedy selection of linearly independent forms -/

@[expose] public section

namespace SpinCorrelations

open Submodule

/-- The vector `(s_1, …, s_m) ∈ ℝ^m` of signs. -/
def sgn {m : ℕ} (s : SignVec m) : Fin m → ℝ := fun i => (spin (s i) : ℝ)

theorem sgn_injective {m : ℕ} : Function.Injective (sgn (m := m)) := by
  intro s s' h
  funext i
  have := congrFun h i
  cases h1 : s i <;> cases h2 : s' i <;> simp_all [sgn, spin] <;> norm_num at this

theorem signDot_eq_dotProduct {m : ℕ} (s : SignVec m) (v : Fin m → ℝ) : signDot s v = sgn s ⬝ᵥ v := rfl

/-- The sign vectors span `ℝ^m`: `2 e_i` is the difference of two of them (line 863). -/
theorem span_sgn (m : ℕ) : span ℝ (Set.range (sgn (m := m))) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ' v]
  refine sum_mem fun i _ => smul_mem _ _ ?_
  have h : (Pi.single i 1 : Fin m → ℝ) = (2 : ℝ)⁻¹ • (sgn (fun _ => true) - sgn fun j => !decide (i = j)) := by
    funext j
    by_cases hij : i = j
    · subst hij; simp [sgn, spin]; norm_num
    · simp [sgn, spin, hij]
  rw [h]
  exact smul_mem _ _ (sub_mem (subset_span ⟨_, rfl⟩) (subset_span ⟨_, rfl⟩))

/-- At most `dim W` coordinates are needed to determine a vector of a subspace `W` of `ℝ^m` (lines 866-867). -/
theorem exists_injective_coordinates {m : ℕ} (W : Submodule ℝ (Fin m → ℝ)) :
    ∃ C : Finset (Fin m), C.card ≤ Module.finrank ℝ W ∧ ∀ w ∈ W, (∀ i ∈ C, w i = 0) → w = 0 := by
  induction hd : Module.finrank ℝ W using Nat.strong_induction_on generalizing W with
  | _ d ih =>
    by_cases hW : ∀ w ∈ W, w = 0
    · exact ⟨∅, by simp, fun w hw _ => hW w hw⟩
    · push Not at hW
      obtain ⟨w, hw, hw0⟩ := hW
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      set W' := W ⊓ LinearMap.ker (LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ) with hW'
      have hlt : W' < W := lt_of_le_of_ne inf_le_left fun h => hi (by
        have : w ∈ W' := h ▸ hw
        exact this.2)
      obtain ⟨C, hC, hC'⟩ := ih _ (hd ▸ finrank_lt_finrank_of_lt hlt) W' rfl
      refine ⟨insert i C, ?_, fun u hu h0 => ?_⟩
      · have := finrank_lt_finrank_of_lt hlt
        have := Finset.card_insert_le i C
        omega
      · exact hC' u ⟨hu, h0 i (Finset.mem_insert_self _ _)⟩ fun j hj => h0 j (Finset.mem_insert_of_mem hj)

/-- Lines 866-869. A subspace of dimension `i` contains at most `2^i` sign vectors. They come in opposite pairs, so
at most `2^{i-1}` have first coordinate `1`: twice the number of these is at most `2^i` (so there is none for `i = 0`). -/
theorem two_mul_card_reps_le {m : ℕ} (hm : 1 ≤ m) (W : Submodule ℝ (Fin m → ℝ)) (R : Finset (SignVec m))
    (hR : ∀ s ∈ R, sgn s ∈ W ∧ s ⟨0, hm⟩ = true) : 2 * R.card ≤ 2 ^ Module.finrank ℝ W := by
  obtain ⟨C, hC, hinj⟩ := exists_injective_coordinates W
  set g : Bool × SignVec m → SignVec m := fun p => if p.1 then p.2 else fun i => !p.2 i with hg
  have hneg : ∀ s : SignVec m, sgn (fun i => !s i) = -sgn s := fun s => by
    funext i; cases h : s i <;> simp [sgn, spin, h]
  have hgW : ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ R, sgn (g p) ∈ W := by
    rintro ⟨b, s⟩ hp
    have hs := (hR s (Finset.mem_product.1 hp).2).1
    cases b
    · simp only [hg, Bool.false_eq_true, ite_false, hneg]; exact neg_mem hs
    · simpa [hg] using hs
  have hcard : 2 * R.card = ((Finset.univ : Finset Bool) ×ˢ R).card := by
    rw [Finset.card_product]; simp
  rw [hcard]
  refine le_trans (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (C → Bool)))
    (fun p i => g p i) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_) ?_
  · intro p hp p' hp' h
    have h1 : g p = g p' := by
      refine sgn_injective (sub_eq_zero.1 (hinj _ (sub_mem (hgW p hp) (hgW p' hp')) fun i hi => ?_))
      have := congrFun h ⟨i, hi⟩
      simp only at this
      simp only [Pi.sub_apply, sgn, this, sub_self]
    obtain ⟨b, s⟩ := p
    obtain ⟨b', s'⟩ := p'
    have h2 := (hR s (Finset.mem_product.1 hp).2).2
    have h3 := (hR s' (Finset.mem_product.1 hp').2).2
    have h0 := congrFun h1 ⟨0, hm⟩
    cases b <;> cases b' <;> simp only [hg, Bool.false_eq_true, ite_false, ite_true, h2, h3] at h0 h1
    · refine Prod.ext rfl (funext fun i => ?_)
      have := congrFun h1 i
      simpa using this
    · simp at h0
    · simp at h0
    · exact Prod.ext rfl h1
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right two_pos hC

/-- Lines 859-863: the greedy selection. For every `v` there are sign vectors `t_0, t_1, …`, `t_i` for `i < m` outside
the span of the previous ones, where `|t_i·v|` is the smallest value of `|s·v|` for a sign vector `s` outside this span. In
other words, `t_i` is the first form in the list ordered by absolute value that is linearly independent of those retained
before. -/
theorem exists_greedy {m : ℕ} (v : Fin m → ℝ) : ∃ t : ℕ → SignVec m, ∀ i < m,
    sgn (t i) ∉ span ℝ ((fun j => sgn (t j)) '' Set.Iio i) ∧
      ∀ s : SignVec m, sgn s ∉ span ℝ ((fun j => sgn (t j)) '' Set.Iio i) → |signDot (t i) v| ≤ |signDot s v| := by
  suffices h : ∀ k ≤ m, ∃ t : ℕ → SignVec m, ∀ i < k,
      sgn (t i) ∉ span ℝ ((fun j => sgn (t j)) '' Set.Iio i) ∧
        ∀ s : SignVec m, sgn s ∉ span ℝ ((fun j => sgn (t j)) '' Set.Iio i) → |signDot (t i) v| ≤ |signDot s v| from
    h m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ _ => true, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro hk
    obtain ⟨t, ht⟩ := ih (by omega)
    set W := span ℝ ((fun j => sgn (t j)) '' Set.Iio k) with hW
    have hdim : Module.finrank ℝ W ≤ k := by
      have hf : ((fun j => sgn (t j)) '' Set.Iio k) = ((Finset.range k).image fun j => sgn (t j) : Finset (Fin m → ℝ)) := by
        ext; simp
      rw [hW, hf]
      exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (Finset.card_range k).le)
    have hne : ∃ s : SignVec m, sgn s ∉ W := by
      by_contra h
      push Not at h
      have : W = ⊤ := by
        rw [eq_top_iff, ← span_sgn m, span_le]
        rintro _ ⟨s, rfl⟩; exact h s
      rw [this, finrank_top, Module.finrank_fin_fun] at hdim
      omega
    obtain ⟨s₀, hs₀, hmin⟩ := Set.exists_min_image {s : SignVec m | sgn s ∉ W} (fun s => |signDot s v|)
      (Set.toFinite _) hne
    have him : ∀ i ≤ k, (fun j => sgn (Function.update t k s₀ j)) '' Set.Iio i = (fun j => sgn (t j)) '' Set.Iio i :=
      fun i hi => Set.image_congr fun j hj => by
        rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hj hi))]
    refine ⟨Function.update t k s₀, fun i hi => ?_⟩
    rw [him i (by omega)]
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with h | rfl
    · rw [Function.update_of_ne h.ne]; exact ht i h
    · rw [Function.update_self]; exact ⟨hs₀, hmin⟩

/-- The retained vectors are linearly independent, so there are `m` of them and they form a basis. -/
theorem linearIndependent_of_greedy {E : Type*} [AddCommGroup E] [Module ℝ E] {u : ℕ → E} {k : ℕ}
    (h : ∀ i < k, u i ∉ span ℝ (u '' Set.Iio i)) : LinearIndependent ℝ fun i : Fin k => u i := by
  induction k with
  | zero => exact linearIndependent_empty_type
  | succ k ih =>
    have e : Set.range (fun i : Fin k => u i) = u '' Set.Iio k := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    have h1 := (ih fun i hi => h i (by omega)).finSnoc (x := u k) (by rw [e]; exact h k (Nat.lt_succ_self k))
    convert h1 using 1
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp

/-- The values `x_i = |t_i·v|` of the retained forms increase. -/
theorem greedy_mono {m : ℕ} {v : Fin m → ℝ} {t : ℕ → SignVec m} (ht : ∀ i < m,
    sgn (t i) ∉ span ℝ ((fun j => sgn (t j)) '' Set.Iio i) ∧
      ∀ s : SignVec m, sgn s ∉ span ℝ ((fun j => sgn (t j)) '' Set.Iio i) → |signDot (t i) v| ≤ |signDot s v|)
    {i j : ℕ} (hij : i ≤ j) (hj : j < m) : |signDot (t i) v| ≤ |signDot (t j) v| :=
  (ht i (by omega)).2 _ fun h => (ht j hj).1 (span_mono (Set.image_mono (Set.Iio_subset_Iio hij)) h)

/-- Lines 870-876, (2.33). At most `b_i = 2^{i-1}` forms (`b_0 = 0`) have absolute value less than `x_i`
(`i` counted from zero). So in the ordered list, the form at position `p` (from zero) is at least `x_i`, where `b_i ≤ p < b_{i+1}`,
i.e. `i` is the number `size p` of binary digits of `p`. The product over `p < D` is `∏ x_i^{b_{i+1} - b_i}`, see
`prod_size_eq`. -/
theorem formProduct_ge {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} {t : ℕ → SignVec m} (ht : ∀ i < m,
    sgn (t i) ∉ span ℝ ((fun j => sgn (t j)) '' Set.Iio i) ∧
      ∀ s : SignVec m, sgn s ∉ span ℝ ((fun j => sgn (t j)) '' Set.Iio i) → |signDot (t i) v| ≤ |signDot s v|) :
    ∏ p ∈ Finset.range (2 ^ (m - 1)), |signDot (t (Nat.size p)) v| ≤ formProduct v := by
  set D := 2 ^ (m - 1) with hD
  set a : Fin D → ℝ := fun p => |signDot (signSeq m (p + 1)) v| with ha
  have hF : formProduct v = ∏ p : Fin D, a p := by
    rw [formProduct, ← Finset.prod_range fun p => |signDot (signSeq m (p + 1)) v|, Finset.range_eq_Ico,
      Finset.prod_Ico_add' (fun p => |signDot (signSeq m p) v|) 0 D 1]
    rfl
  set σ := Tuple.sort a with hσ
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  rw [hF, ← Equiv.prod_comp σ, Finset.prod_range]
  refine Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) fun p _ => ?_
  by_contra hlt
  rw [not_le] at hlt
  set i := Nat.size (p : ℕ) with hi
  have him : i < m := by
    have : i ≤ m - 1 := Nat.size_le.2 p.2
    omega
  have hbij := signSeq_bijOn_aux hm
  set R : Finset (SignVec m) := (Finset.Iic p).image fun p' => signSeq m (σ p' + 1) with hR
  have hmem : ∀ q : Fin D, (q : ℕ) + 1 ∈ Set.Icc 1 (2 ^ (m - 1)) := fun q => ⟨by omega, q.2⟩
  have hRc : R.card = p + 1 := by
    rw [hR, Finset.card_image_of_injective, Fin.card_Iic]
    intro q q' h
    have := hbij.injOn (hmem _) (hmem _) h
    exact σ.injective (Fin.ext (by omega))
  set W := span ℝ ((fun j => sgn (t j)) '' Set.Iio i) with hW
  have h1 := two_mul_card_reps_le hm W R fun s hs => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨?_, hbij.mapsTo (hmem _) ⟨0, hm⟩ rfl⟩
    by_contra h
    exact absurd ((ht i him).2 _ h) (not_le.2 ((hmono (Finset.mem_Iic.1 hq)).trans_lt hlt))
  have hdim : Module.finrank ℝ W ≤ i := by
    have hf : ((fun j => sgn (t j)) '' Set.Iio i) = ((Finset.range i).image fun j => sgn (t j) : Finset (Fin m → ℝ)) := by
      ext; simp
    rw [hW, hf]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (Finset.card_range i).le)
  have h2 := h1.trans (Nat.pow_le_pow_right two_pos hdim)
  rw [hRc] at h2
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · rw [h0] at h2; omega
  · have h3 : 2 ^ (i - 1) ≤ (p : ℕ) := Nat.lt_size.1 (by omega)
    have h4 : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ', Nat.sub_add_cancel h0]
    omega

/-- `∏_{p < 2^M} x_{size p} = x_0 ∏_{1 ≤ i ≤ M} x_i^{2^{i-1}}`: the exponents are `b_{i+1} - b_i` for `b_0 = 0`, `b_i = 2^{i-1}`. -/
theorem prod_size_eq (x : ℕ → ℝ) (M : ℕ) :
    ∏ p ∈ Finset.range (2 ^ M), x (Nat.size p) = x 0 * ∏ i ∈ Finset.range M, x (i + 1) ^ 2 ^ i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, mul_two, Finset.prod_range_add, ih, Finset.prod_range_succ, mul_assoc]
    congr 2
    rw [Finset.prod_congr rfl (g := fun _ => x (M + 1)) fun p hp => ?_, Finset.prod_const, Finset.card_range]
    have hp' := Finset.mem_range.1 hp
    congr 1
    refine le_antisymm (Nat.size_le.2 (by rw [pow_succ]; omega)) (Nat.lt_size.2 (by omega))

end SpinCorrelations

end
