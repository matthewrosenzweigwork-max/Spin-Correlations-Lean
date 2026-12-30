module

public import SpinCorrelations.Lib.Matrix.SingularValues

/-! The noncentral singular values of `M = diag(d) + tS`, and the trial vector for the least one (lines 531-547). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

theorem matM_eq_add (v : Fin m → ℝ) (t : ℝ) :
    matM v t = diagonal (fun j : Fin (2 ^ (m - 1)) => (signDot (signSeq m (j + 1)) v : ℂ)) + matM 0 t := by
  ext i j
  have h0 : signDot (signSeq m (i + 1)) 0 = 0 := by simp [signDot]
  simp only [matM, Matrix.add_apply, diagonal_apply, h0, Complex.ofReal_zero, ite_self, zero_add]

theorem conjTranspose_mul_matM_zero (m : ℕ) (t : ℝ) :
    (matM (0 : Fin m → ℝ) t)ᴴ * matM 0 t =
      diagonal fun j : Fin (2 ^ (m - 1)) => ((if (j : ℕ) + 1 < 2 ^ (m - 1) then t ^ 2 else 0 : ℝ) : ℂ) := by
  have e : ∀ i j : Fin (2 ^ (m - 1)), matM (0 : Fin m → ℝ) t i j = (t : ℂ) * if (i : ℕ) = j + 1 then 1 else 0 := fun i j => by
    simp [matM, signDot]
  ext j k
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [conjTranspose_apply, e]
  by_cases hj : (j : ℕ) + 1 < 2 ^ (m - 1)
  · rw [Finset.sum_eq_single ⟨j + 1, hj⟩ (fun b _ hb => by simp [Fin.ext_iff.not.1 hb]) (fun h => (h (Finset.mem_univ _)).elim)]
    by_cases hjk : j = k
    · subst hjk; simp [hj]; ring
    · simp [hjk, Fin.ext_iff.not.1 hjk]
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro b _
      have : ¬ (b : ℕ) = j + 1 := by have := b.2; omega
      simp [this]

/-- `tS` has `D - 1` singular values `|t|` and one `0`, lines 533-534. -/
theorem sv_matM_zero (m : ℕ) (t : ℝ) {n : ℕ} (hn : n < 2 ^ (m - 1)) :
    sv (matM (0 : Fin m → ℝ) t) n = if n + 1 < 2 ^ (m - 1) then |t| else 0 := by
  set M := matM (0 : Fin m → ℝ) t with hM
  have hc : Fintype.card (Fin (2 ^ (m - 1))) = 2 ^ (m - 1) := Fintype.card_fin _
  refine map_range_unique (sv_antitone M) (g := fun n => if n + 1 < 2 ^ (m - 1) then |t| else 0) ?_ ?_ hn
  · intro a b hab
    dsimp only
    split_ifs with h1 h2 h2
    exacts [le_rfl, (h2 (by omega)).elim, abs_nonneg t, le_rfl]
  · have h1 := (isHermitian_conjTranspose_mul_self M).roots_charpoly_eq_eigenvalues
    have h2 : ((Mᴴ * M).charpoly.roots) =
        Finset.univ.val.map fun j : Fin (2 ^ (m - 1)) => ((if (j : ℕ) + 1 < 2 ^ (m - 1) then t ^ 2 else 0 : ℝ) : ℂ) := by
      rw [conjTranspose_mul_matM_zero, charpoly_diagonal]
      have := Polynomial.roots_multiset_prod_X_sub_C
        (Finset.univ.val.map fun j : Fin (2 ^ (m - 1)) => ((if (j : ℕ) + 1 < 2 ^ (m - 1) then t ^ 2 else 0 : ℝ) : ℂ))
      rwa [Multiset.map_map] at this
    have h3 := congrArg (Multiset.map fun z : ℂ => √z.re) (h1.symm.trans h2)
    rw [Multiset.map_map, Multiset.map_map] at h3
    have h4 := map_sqrt_eigenvalues M
    rw [hc] at h4
    refine h4.symm.trans ((?_ : _ = _).trans (h3.trans ?_))
    · rfl
    · rw [Fin.univ_val_map, List.ofFn_eq_map]
      change _ = (((List.range (2 ^ (m - 1))).map fun n => if n + 1 < 2 ^ (m - 1) then |t| else 0 : List ℝ) : Multiset ℝ)
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, Complex.ofReal_re]
      split_ifs
      · exact Real.sqrt_sq_eq_abs t
      · exact Real.sqrt_zero

theorem norm_diagonal_signSeq_le (v : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ c) :
    ‖(diagonal (fun j : Fin (2 ^ (m - 1)) => (signDot (signSeq m (j + 1)) v : ℂ)) : Matrix _ _ ℂ)‖ ≤ c := by
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).2 fun j => ?_
  rw [Complex.norm_real]
  exact hd _ (by omega) j.2

/-- Lines 533-535: `tS` has `D - 1` singular values `t` and one `0`; so the `D - 1` largest singular values of `M` lie within `qt`
of `t`, for every bound `qt = c ≥ |d_j|`. Weyl's inequality for singular values. -/
theorem abs_sv_matM_sub_le (v : Fin m → ℝ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ c) {n : ℕ} (hn : n + 1 < 2 ^ (m - 1)) :
    sv (matM (0 : Fin m → ℝ) t) n = t ∧ sv (matM (0 : Fin m → ℝ) t) (2 ^ (m - 1) - 1) = 0 ∧ |sv (matM v t) n - t| ≤ c := by
  have h1 : sv (matM (0 : Fin m → ℝ) t) n = t := by
    rw [sv_matM_zero m t (by omega)]; simp [hn, abs_of_nonneg ht]
  refine ⟨h1, ?_, ?_⟩
  · rw [sv_matM_zero m t (by omega)]
    simp [show ¬ 2 ^ (m - 1) - 1 + 1 < 2 ^ (m - 1) by omega]
  · have h2 := abs_sv_sub_sv_le (matM v t) (matM 0 t) n
    rw [h1] at h2
    refine h2.trans ?_
    rw [matM_eq_add v t, add_sub_cancel_right]
    exact norm_diagonal_signSeq_le v hc hd

/-! ### The trial vector -/

/-- `u_{j+1} = (-1)^j ∏_{i ≤ j} d_i/t`, lines 538-541; `0`-based. -/
noncomputable def trialVec (v : Fin m → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j * ∏ i ∈ Finset.range j, signDot (signSeq m (i + 1)) v / t

theorem trialVec_zero (v : Fin m → ℝ) (t : ℝ) : trialVec v t 0 = 1 := by simp [trialVec]

theorem trialVec_succ (v : Fin m → ℝ) (t : ℝ) (j : ℕ) :
    trialVec v t (j + 1) = -(signDot (signSeq m (j + 1)) v / t) * trialVec v t j := by
  simp only [trialVec, Finset.prod_range_succ, pow_succ]; ring

/-- Lines 537-543: `u_1 = 1`, `u_{j+1} = -(d_j/t) u_j`, `M* u = d_D u_D e_D` and `‖u‖ ≥ 1`. -/
theorem trialVec_spec (v : Fin m → ℝ) {t : ℝ} (ht : t ≠ 0) :
    trialVec v t 0 = 1 ∧ (∀ j, trialVec v t (j + 1) = -(signDot (signSeq m (j + 1)) v / t) * trialVec v t j) ∧
      ((matM v t)ᴴ *ᵥ fun j : Fin (2 ^ (m - 1)) => (trialVec v t j : ℂ)) =
        (fun j : Fin (2 ^ (m - 1)) => if (j : ℕ) + 1 = 2 ^ (m - 1) then
          ((signDot (signSeq m (2 ^ (m - 1))) v * trialVec v t (2 ^ (m - 1) - 1) : ℝ) : ℂ) else 0) ∧
      1 ≤ ‖(WithLp.toLp 2 fun j : Fin (2 ^ (m - 1)) => (trialVec v t j : ℂ) : EuclideanSpace ℂ (Fin (2 ^ (m - 1))))‖ := by
  refine ⟨trialVec_zero v t, trialVec_succ v t, ?_, ?_⟩
  · funext j
    have e : ∀ i : Fin (2 ^ (m - 1)), (matM v t)ᴴ j i * (trialVec v t i : ℂ) =
        (if i = j then ((signDot (signSeq m (j + 1)) v * trialVec v t j : ℝ) : ℂ) else 0) +
          if (i : ℕ) = j + 1 then ((t * trialVec v t (j + 1) : ℝ) : ℂ) else 0 := fun i => by
      rw [conjTranspose_apply]
      unfold matM
      by_cases h1 : i = j
      · subst h1; simp
      · by_cases h2 : (i : ℕ) = j + 1 <;> simp [h1, h2]
    change ∑ i, (matM v t)ᴴ j i * (trialVec v t i : ℂ) = _
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ite_true]
    by_cases hj : (j : ℕ) + 1 = 2 ^ (m - 1)
    · rw [Finset.sum_eq_zero fun b _ => by simp [show ¬ (b : ℕ) = j + 1 by have := b.2; omega]]
      have h2 : (j : ℕ) = 2 ^ (m - 1) - 1 := by omega
      rw [ite_eq_left hj, add_zero, hj, h2]
    · have hj' : (j : ℕ) + 1 < 2 ^ (m - 1) := by have := j.2; omega
      rw [Finset.sum_eq_single ⟨j + 1, hj'⟩ (fun b _ hb => by simp [Fin.ext_iff.not.1 hb]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [hj, ite_true, ite_false, ← Complex.ofReal_add, trialVec_succ]
      rw [Complex.ofReal_eq_zero]
      field_simp
      ring
  · have h0 : 0 < 2 ^ (m - 1) := by positivity
    have := PiLp.norm_apply_le (p := 2)
      (WithLp.toLp 2 fun j : Fin (2 ^ (m - 1)) => (trialVec v t j : ℂ)) ⟨0, h0⟩
    simpa [trialVec_zero] using this

theorem abs_trialVec (v : Fin m → ℝ) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    |trialVec v t j| = ∏ i ∈ Finset.range j, |signDot (signSeq m (i + 1)) v| / t := by
  rw [trialVec, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [abs_div, abs_of_pos ht]

/-- Lines 543-547: `s_min(M) = s_min(M*) ≤ ‖M*u‖/‖u‖ ≤ |d_D u_D| = t ∏_j |d_j|/t ≤ t q^D`. -/
theorem sMin_matM_le (v : Fin m → ℝ) {t q : ℝ} (ht : 0 < t)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) :
    let u : EuclideanSpace ℂ (Fin (2 ^ (m - 1))) := WithLp.toLp 2 fun j => (trialVec v t j : ℂ)
    sMin (matM v t) = sMin (matM v t)ᴴ ∧ sMin (matM v t)ᴴ ≤ ‖toEuclideanLin (matM v t)ᴴ u‖ / ‖u‖ ∧
      ‖toEuclideanLin (matM v t)ᴴ u‖ / ‖u‖ ≤ |signDot (signSeq m (2 ^ (m - 1))) v * trialVec v t (2 ^ (m - 1) - 1)| ∧
      |signDot (signSeq m (2 ^ (m - 1))) v * trialVec v t (2 ^ (m - 1) - 1)| =
        t * ∏ j ∈ Finset.range (2 ^ (m - 1)), |signDot (signSeq m (j + 1)) v| / t ∧
      t * ∏ j ∈ Finset.range (2 ^ (m - 1)), |signDot (signSeq m (j + 1)) v| / t ≤ t * q ^ (2 ^ (m - 1)) := by
  intro u
  have h0 : 0 < 2 ^ (m - 1) := by positivity
  have : Nonempty (Fin (2 ^ (m - 1))) := ⟨⟨0, h0⟩⟩
  obtain ⟨-, -, h3, h4⟩ := trialVec_spec v ht.ne'
  have hu : 0 < ‖u‖ := one_pos.trans_le h4
  refine ⟨(sMin_conjTranspose _).symm, (le_div_iff₀ hu).2 (sMin_mul_norm_le _ u), ?_, ?_, ?_⟩
  · refine (div_le_self (norm_nonneg _) h4).trans ?_
    have h5 : toEuclideanLin (matM v t)ᴴ u = EuclideanSpace.single (⟨2 ^ (m - 1) - 1, by omega⟩ : Fin (2 ^ (m - 1)))
        ((signDot (signSeq m (2 ^ (m - 1))) v * trialVec v t (2 ^ (m - 1) - 1) : ℝ) : ℂ) := by
      ext j
      refine (congrFun h3 j).trans ?_
      by_cases hj : (j : ℕ) + 1 = 2 ^ (m - 1)
      · have : j = ⟨2 ^ (m - 1) - 1, by omega⟩ := Fin.ext (by simp only; omega)
        rw [ite_eq_left hj, this]; simp
      · have : j ≠ ⟨2 ^ (m - 1) - 1, by omega⟩ := fun h => hj (by rw [h]; simp only; omega)
        simp [hj, this]
    rw [h5, PiLp.norm_single, Complex.norm_real, Real.norm_eq_abs]
  · rw [abs_mul, abs_trialVec v ht]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h0
    rw [hk, Nat.add_sub_cancel, Finset.prod_range_succ]
    field_simp
  · refine mul_le_mul_of_nonneg_left ?_ ht.le
    refine (Finset.prod_le_prod₀ (fun j _ => by positivity) (g := fun _ => q) fun j hj => ?_).trans (by rw [Finset.prod_const, Finset.card_range])
    exact (div_le_iff₀ ht).2 (hd _ (by omega) (Finset.mem_range.1 hj))

end SpinCorrelations

end
