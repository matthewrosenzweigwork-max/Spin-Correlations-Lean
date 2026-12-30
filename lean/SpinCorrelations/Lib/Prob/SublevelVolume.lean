module

public import SpinCorrelations.Lib.Prob.ConeVolume
public import SpinCorrelations.Lib.Prob.SignSpan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The volume of `{F < β}` in `ℝ^m` for `m ≥ 3` -/

@[expose] public section

namespace SpinCorrelations

open Finset MeasureTheory

/-- One piece of `{F < β}` in the `x` variables, as the image of the set `{∏ z_l^{2^l} < β}` in the variables `(r, y)`. -/
def pieceX (M : ℕ) (β : ℝ) : Set (Fin (M + 1) → ℝ) := coneMap M '' sublevelZ M β

/-- Points `0 < x_0 < ⋯ < x_M` with `∏_p x_{size p} < β` belong to the piece. -/
theorem mem_pieceX {M : ℕ} {β : ℝ} {x : ℕ → ℝ} (hx : (fun i : Fin (M + 1) => x i) ∈ coneX M)
    (h : ∏ p ∈ range (2 ^ M), x (Nat.size p) < β) : (fun i : Fin (M + 1) => x i) ∈ pieceX M β := by
  obtain ⟨z, hz, hzx⟩ := (bijOn_coneMap M).1.surjOn hx
  refine ⟨z, ⟨hz, ?_⟩, hzx⟩
  rw [Set.mem_ofPred_eq, ← prod_size_coneMap z fun i => (congrFun hzx i).symm]
  exact h

/-- The exponent of `r_i` in the last integral is larger than `-1` (lines 914-917). -/
theorem neg_one_lt_exponent {M : ℕ} (hM : 2 ≤ M) (l : Fin M) :
    -1 < (l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M := by
  have h := mul_two_pow_lt (m := M + 1) (i := l + 1) (by omega) (by omega) (by omega)
  have h' : ((M : ℝ) + 1) * 2 ^ ((l : ℕ) + 1) < ((l : ℝ) + 1) * 2 ^ (M + 1) := by exact_mod_cast h
  rw [pow_succ, pow_succ] at h'
  have h2 : ((M : ℝ) + 1) * 2 ^ (l : ℕ) / 2 ^ M < (l : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- The constant of one piece: `(1/m) ∏_{i=1}^{m-1} (i - m 2^{i-m})⁻¹`. -/
noncomputable def pieceConst (M : ℕ) : ℝ :=
  1 / (M + 1) * ∏ l : Fin M, 1 / ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M + 1)

theorem pieceConst_pos {M : ℕ} (hM : 2 ≤ M) : 0 < pieceConst M :=
  mul_pos (by positivity) (prod_pos fun l _ => one_div_pos.2 (by linarith [neg_one_lt_exponent hM l]))

/-- Volume of one piece in the `x` variables, by the change of variables of lines 891-901 and the integral of lines 902-917. -/
theorem volume_pieceX {M : ℕ} (hM : 2 ≤ M) {β : ℝ} (hβ : 0 < β) :
    volume (pieceX M β) = ENNReal.ofReal (pieceConst M * β ^ ((M + 1 : ℝ) / 2 ^ M)) := by
  have h1 := lintegral_abs_det_fderiv_eq_addHaar_image volume (measurableSet_sublevelZ M β)
    (fun z _ => (hasFDerivAt_coneMap M z).hasFDerivWithinAt) ((injOn_coneMap M).mono Set.inter_subset_left)
  have h2 : ∫⁻ z in sublevelZ M β, ENNReal.ofReal |(coneDeriv M z).det| =
      ∫⁻ z in sublevelZ M β, ENNReal.ofReal (∏ l, z l ^ (l : ℕ)) :=
    setLIntegral_congr_fun (measurableSet_sublevelZ M β) fun z hz => by
      rw [det_coneDeriv, abs_of_nonneg (prod_nonneg fun l _ => pow_nonneg (hz.1 l).1.le _)]
  rw [pieceX, ← h1, h2, lintegral_sublevelZ M hβ]
  have h3 : ∀ l : Fin M, ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M)) =
      ENNReal.ofReal (1 / ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M + 1)) := fun l => by
    rw [lintegral_rpow_Ioo (neg_one_lt_exponent hM l) zero_le_one, Real.one_rpow]
  simp_rw [h3]
  rw [← ENNReal.ofReal_prod_of_nonneg fun l _ => (one_div_pos.2 (by linarith [neg_one_lt_exponent hM l])).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pieceConst]; ring

/-- The forms `v ↦ t_i·v` of a tuple of sign vectors, as a linear map. -/
noncomputable def signMap {m : ℕ} (τ : Fin m → SignVec m) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  Matrix.mulVecLin (Matrix.of fun i => sgn (τ i))

theorem signMap_apply {m : ℕ} (τ : Fin m → SignVec m) (v : Fin m → ℝ) (i : Fin m) :
    signMap τ v i = signDot (τ i) v := by
  rw [signMap, Matrix.mulVecLin_apply]; rfl

/-- The coefficient matrix is invertible with integer entries, so its absolute determinant is at least one (lines 877-880). -/
theorem one_le_abs_det_signMap {m : ℕ} {τ : Fin m → SignVec m} (h : LinearIndependent ℝ fun i => sgn (τ i)) :
    1 ≤ |LinearMap.det (signMap τ)| := by
  have e : (Matrix.of fun i => sgn (τ i)) = (Int.castRingHom ℝ).mapMatrix (Matrix.of fun i j => spin (τ i j)) := by
    ext i j; simp [sgn]
  have h0 : (Matrix.of fun i => sgn (τ i)).det ≠ 0 := by
    have := Matrix.isUnit_iff_isUnit_det (Matrix.of fun i => sgn (τ i)) |>.1
      (Matrix.linearIndependent_row_iff_isUnit.1 h)
    exact this.ne_zero
  rw [signMap, Matrix.det_mulVecLin]
  rw [e, ← RingHom.map_det] at h0 ⊢
  simp only [eq_intCast, ne_eq, Int.cast_eq_zero] at h0 ⊢
  exact_mod_cast Int.one_le_abs h0

/-- The zero set of a nonzero linear form is null. -/
theorem volume_dot_eq_zero {m : ℕ} {w : Fin m → ℝ} (hw : w ≠ 0) : volume {v : Fin m → ℝ | w ⬝ᵥ v = 0} = 0 := by
  set f : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => w ⬝ᵥ v, map_add' := dotProduct_add w, map_smul' := fun c v => dotProduct_smul c w v } with hf
  have : {v : Fin m → ℝ | w ⬝ᵥ v = 0} = (LinearMap.ker f : Set (Fin m → ℝ)) := rfl
  rw [this]
  refine Measure.addHaar_submodule volume _ fun h => hw ?_
  have : w ∈ LinearMap.ker f := h ▸ Submodule.mem_top
  exact dotProduct_self_eq_zero.1 this

/-- Ties and zeros have measure zero: almost surely all `s·v` are nonzero and distinct (lines 880-881). -/
theorem ae_signDot {m : ℕ} (hm : 1 ≤ m) : ∀ᵐ v : Fin m → ℝ, ∀ s : SignVec m, signDot s v ≠ 0 ∧
    ∀ s' : SignVec m, s ≠ s' → signDot s v ≠ signDot s' v := by
  rw [ae_all_iff]
  intro s
  refine Filter.Eventually.and ?_ (ae_all_iff.2 fun s' => ?_)
  · rw [ae_iff]
    simp only [not_not, signDot_eq_dotProduct]
    refine volume_dot_eq_zero fun h => ?_
    have := congrFun h ⟨0, hm⟩
    cases h' : s ⟨0, hm⟩ <;> simp [sgn, spin, h'] at this
  · by_cases hs : s = s'
    · simp [hs]
    · rw [ae_iff]
      refine measure_mono_null (fun v hv => ?_) (volume_dot_eq_zero (sub_ne_zero.2 fun h => hs (sgn_injective h)))
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at hv
      obtain ⟨-, hv⟩ := hv
      rw [signDot_eq_dotProduct, signDot_eq_dotProduct] at hv
      rw [Set.mem_ofPred_eq, sub_dotProduct, hv, sub_self]

/-- Lines 877-881. Outside a null set, `{F < β}` is covered by finitely many pieces, one for each tuple `τ` of
`m` linearly independent sign vectors (basis and signs). On such a piece `x = (τ_i·v)_i` satisfies
`0 < x_1 < ⋯ < x_m`, `∏ x_i^{b_i - b_{i-1}} < β`; the volume in `v` is at most the volume in `x`. -/
theorem volume_formProduct_le_sum {M : ℕ} (β : ℝ) :
    volume {v : Fin (M + 1) → ℝ | formProduct v < β} ≤
      ∑ _τ : Fin (M + 1) → SignVec (M + 1), volume (pieceX M β) := by
  classical
  set T : Finset (Fin (M + 1) → SignVec (M + 1)) := univ.filter fun τ => LinearIndependent ℝ fun i => sgn (τ i)
  have hsub : ∀ᵐ v : Fin (M + 1) → ℝ, v ∈ {v | formProduct v < β} →
      v ∈ ⋃ τ ∈ T, signMap τ ⁻¹' pieceX M β := by
    filter_upwards [ae_signDot (m := M + 1) (by omega)] with v hv hF
    obtain ⟨t, ht⟩ := exists_greedy v
    -- absorb the signs
    set τ : ℕ → SignVec (M + 1) := fun i => if 0 < signDot (t i) v then t i else fun j => !t i j with hτ
    have hneg : ∀ s : SignVec (M + 1), sgn (fun i => !s i) = -sgn s := fun s => by
      funext i; cases h : s i <;> simp [sgn, spin, h]
    have hval : ∀ i, signDot (τ i) v = |signDot (t i) v| := fun i => by
      by_cases h : 0 < signDot (t i) v
      · simp only [hτ, h, ite_true, abs_of_pos h]
      · simp only [hτ, h, ite_false]
        rw [abs_of_nonpos (not_lt.1 h), signDot_eq_dotProduct, hneg, neg_dotProduct, ← signDot_eq_dotProduct]
    have hli : LinearIndependent ℝ fun i : Fin (M + 1) => sgn (τ i) := by
      have h0 := linearIndependent_of_greedy (u := fun j => sgn (t j)) fun i hi => (ht i hi).1
      have h1 := h0.units_smul fun i : Fin (M + 1) => if 0 < signDot (t i) v then (1 : ℝˣ) else -1
      convert h1 using 1
      funext i
      by_cases h : 0 < signDot (t i) v
      · simp [hτ, h]
      · simp only [hτ, h, ite_false, hneg, Pi.smul_apply', Units.neg_smul, one_smul]
    have hinj : ∀ i j : Fin (M + 1), i ≠ j → signDot (τ i) v ≠ signDot (τ j) v := fun i j hij =>
      (hv _).2 _ fun h => hij (hli.injective (congrArg sgn h))
    simp only [Set.mem_iUnion]
    refine ⟨fun i => τ i, by simp only [T, mem_filter, mem_univ, true_and]; exact hli, ?_⟩
    have e : signMap (fun i : Fin (M + 1) => τ i) v = fun i : Fin (M + 1) => |signDot (t i) v| := by
      funext i; rw [signMap_apply, hval]
    rw [Set.mem_preimage, e]
    refine mem_pieceX (x := fun i => |signDot (t i) v|) ⟨fun i => abs_pos.2 (hv _).1, fun i j hij => ?_⟩
      ((formProduct_ge (m := M + 1) (by omega) ht).trans_lt hF)
    refine lt_of_le_of_ne (greedy_mono ht hij.le j.2) fun h => hinj i j hij.ne ?_
    rw [hval, hval]; exact h
  calc volume {v : Fin (M + 1) → ℝ | formProduct v < β}
      ≤ volume (⋃ τ ∈ T, signMap τ ⁻¹' pieceX M β) := measure_mono_ae hsub
    _ ≤ ∑ τ ∈ T, volume (signMap τ ⁻¹' pieceX M β) := measure_biUnion_finset_le _ _
    _ ≤ ∑ τ ∈ T, volume (pieceX M β) := sum_le_sum fun τ hτ => by
        have h1 := one_le_abs_det_signMap (mem_filter.1 hτ).2
        have h0 : LinearMap.det (signMap τ) ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
        rw [Measure.addHaar_preimage_linearMap volume h0]
        refine mul_le_of_le_one_left' ?_
        rw [← ENNReal.ofReal_one, abs_inv]
        exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ h1)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- Line 852 (proof at 859-917). For `m ≥ 3` there is `C_m` with `|{v ∈ ℝ^m : F(v) < β}| ≤ C_m β^{m/D}` for all
`β > 0`. -/
theorem volume_formProduct_lt_le {m : ℕ} (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β →
    volume {v : Fin m → ℝ | formProduct v < β} ≤ ENNReal.ofReal (C * β ^ ((m : ℝ) / 2 ^ (m - 1))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hM : 2 ≤ M := by omega
  set N := Fintype.card (Fin (M + 1) → SignVec (M + 1)) with hN
  have hN0 : 0 < N := Fintype.card_pos
  refine ⟨N * pieceConst M, mul_pos (by exact_mod_cast hN0) (pieceConst_pos hM), fun β hβ => ?_⟩
  refine (volume_formProduct_le_sum β).trans (le_of_eq ?_)
  rw [sum_const, card_univ, volume_pieceX hM hβ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.add_sub_cancel]
  congr 1
  push_cast; ring

end SpinCorrelations

end
