module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.Nat.Size

/-! # The substitution `r_i = x_i / x_{i+1}`, `y = x_m` on the cone `0 < x_1 < ⋯ < x_m`

Indices are counted from zero; `m = M + 1`, and the last variable `z_M` is `y`. -/

@[expose] public section

namespace SpinCorrelations

open Finset MeasureTheory

/-- The variables `(r_1, …, r_{m-1}, y)`: `0 < r_i < 1`, `0 < y`. -/
def boxZ (M : ℕ) : Set (Fin (M + 1) → ℝ) := {z | ∀ l, 0 < z l ∧ (l ≠ Fin.last M → z l < 1)}

/-- The cone `0 < x_1 < ⋯ < x_m`. -/
def coneX (M : ℕ) : Set (Fin (M + 1) → ℝ) := {x | (∀ i, 0 < x i) ∧ StrictMono x}

/-- `x_i = y ∏_{j ≥ i} r_j` (line 886). -/
def coneMap (M : ℕ) (z : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ := fun i => ∏ l ∈ Ici i, z l

theorem coneMap_castSucc {M : ℕ} (z : Fin (M + 1) → ℝ) (i : Fin M) :
    coneMap M z i.castSucc = z i.castSucc * coneMap M z i.succ := by
  have h : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
    ext j; simp only [mem_Ici, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
  rw [coneMap, h, prod_insert (by simp [Fin.le_def])]
  rfl

theorem coneMap_last {M : ℕ} (z : Fin (M + 1) → ℝ) : coneMap M z (Fin.last M) = z (Fin.last M) := by
  have h : Ici (Fin.last M) = {Fin.last M} := by
    ext j; simp only [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]; omega
  rw [coneMap, h, prod_singleton]

theorem coneMap_pos {M : ℕ} {z : Fin (M + 1) → ℝ} (hz : z ∈ boxZ M) (i : Fin (M + 1)) : 0 < coneMap M z i :=
  prod_pos fun l _ => (hz l).1

/-- The derivative of the substitution. -/
noncomputable def coneDeriv (M : ℕ) (z : Fin (M + 1) → ℝ) : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ j ∈ Ici i, (∏ l ∈ (Ici i).erase j, z l) • ContinuousLinearMap.proj j

theorem hasFDerivAt_coneMap (M : ℕ) (z : Fin (M + 1) → ℝ) : HasFDerivAt (coneMap M) (coneDeriv M z) z := by
  refine hasFDerivAt_pi.2 fun i => ?_
  exact HasFDerivAt.finsetProd (u := Ici i) (g := fun l (z : Fin (M + 1) → ℝ) => z l)
    fun l _ => hasFDerivAt_apply l z

/-- The derivative is upper triangular with diagonal entries `x_{i+1}`, …, `1`; its determinant is `∏ z_l^l`, that is
`y^{m-1} ∏ r_i^{i-1}` (lines 897-901). -/
theorem det_coneDeriv (M : ℕ) (z : Fin (M + 1) → ℝ) : (coneDeriv M z).det = ∏ l, z l ^ (l : ℕ) := by
  have hent : ∀ i j, LinearMap.toMatrix' (coneDeriv M z : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) i j =
      if i ≤ j then ∏ l ∈ (Ici i).erase j, z l else 0 := by
    intro i j
    rw [LinearMap.toMatrix'_apply]
    have h : coneDeriv M z (Pi.single j 1) i = ∑ j' ∈ Ici i, (∏ l ∈ (Ici i).erase j', z l) * (Pi.single j 1 : Fin (M + 1) → ℝ) j' := by
      simp [coneDeriv]
    refine h.trans ?_
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_Ici]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_of_isUpperTriangular]
  · simp_rw [hent, le_refl, ite_true]
    have h : ∀ i : Fin (M + 1), (Ici i).erase i = Ioi i := fun i => by
      ext j; simp only [mem_erase, mem_Ici, mem_Ioi]; exact ⟨fun h => lt_of_le_of_ne h.2 h.1.symm, fun h => ⟨h.ne', h.le⟩⟩
    simp_rw [h]
    rw [prod_comm' (t' := univ) (s' := fun l => Iio l) (by simp)]
    exact prod_congr rfl fun l _ => by rw [prod_const, Fin.card_Iio]
  · intro i j hij
    rw [hent, ite_eq_right (not_le.2 (show j < i from hij))]

theorem injOn_coneMap (M : ℕ) : Set.InjOn (coneMap M) (boxZ M) := by
  intro z hz z' hz' h
  funext l
  induction l using Fin.lastCases with
  | last => rw [← coneMap_last z, ← coneMap_last z', h]
  | cast i =>
    have h1 := coneMap_castSucc z i
    rw [h, coneMap_castSucc z' i] at h1
    exact (mul_right_cancel₀ (coneMap_pos hz' i.succ).ne' h1).symm

/-- Lines 897-901 (and 881-886): the substitution is a bijection of `{0 < r_i < 1, 0 < y}` onto `{0 < x_1 < ⋯ < x_m}`,
differentiable with determinant `y^{m-1} ∏ r_i^{i-1}`. -/
theorem bijOn_coneMap (M : ℕ) : Set.BijOn (coneMap M) (boxZ M) (coneX M) ∧
    ∀ z, HasFDerivAt (coneMap M) (coneDeriv M z) z ∧ (coneDeriv M z).det = ∏ l, z l ^ (l : ℕ) := by
  refine ⟨⟨fun z hz => ⟨coneMap_pos hz, Fin.strictMono_iff_lt_succ.2 fun i => ?_⟩, injOn_coneMap M, ?_⟩,
    fun z => ⟨hasFDerivAt_coneMap M z, det_coneDeriv M z⟩⟩
  · rw [coneMap_castSucc]
    exact mul_lt_of_lt_one_left (coneMap_pos hz _) ((hz _).2 (Fin.castSucc_lt_last i).ne)
  · rintro x ⟨hx, hmono⟩
    set z : Fin (M + 1) → ℝ := Fin.lastCases (x (Fin.last M)) fun i => x i.castSucc / x i.succ with hz
    have hzl : z (Fin.last M) = x (Fin.last M) := by simp [hz]
    have hzc : ∀ i : Fin M, z i.castSucc = x i.castSucc / x i.succ := fun i => by simp [hz]
    refine ⟨z, fun l => ?_, funext fun l => ?_⟩
    · induction l using Fin.lastCases with
      | last => exact ⟨by rw [hzl]; exact hx _, fun h => absurd rfl h⟩
      | cast i =>
        rw [hzc]
        exact ⟨div_pos (hx _) (hx _), fun _ => (div_lt_one (hx _)).2 (hmono (Fin.castSucc_lt_succ))⟩
    · induction l using Fin.reverseInduction with
      | last => rw [coneMap_last, hzl]
      | cast i ih => rw [coneMap_castSucc, ih, hzc, div_mul_cancel₀ _ (hx _).ne']

/-- Lines 881-895: `∏_i x_i^{b_{i+1} - b_i} = y^D ∏ r_j^{b_j}`. In the form with positions `p < D = 2^M`,
`∏_p x_{size p} = ∏_l z_l^{2^l}`: the exponent of `z_l` is the number of `p` with `size p ≤ l`, i.e. `p < 2^l`. -/
theorem prod_size_coneMap {M : ℕ} (z : Fin (M + 1) → ℝ) {x : ℕ → ℝ} (hx : ∀ i : Fin (M + 1), x i = coneMap M z i) :
    ∏ p ∈ range (2 ^ M), x (Nat.size p) = ∏ l : Fin (M + 1), z l ^ 2 ^ (l : ℕ) := by
  have h1 : ∀ p ∈ range (2 ^ M), x (Nat.size p) = ∏ l ∈ (univ : Finset (Fin (M + 1))).filter (fun l : Fin (M + 1) => Nat.size p ≤ (l : ℕ)), z l := by
    intro p hp
    have h : Nat.size p < M + 1 := Nat.lt_succ_of_le (Nat.size_le.2 (mem_range.1 hp))
    have := hx ⟨Nat.size p, h⟩
    simp only at this
    rw [this, coneMap]
    refine prod_congr ?_ fun _ _ => rfl
    ext l; simp [Fin.le_def]
  rw [prod_congr rfl h1, prod_comm' (t' := (univ : Finset (Fin (M + 1)))) (s' := fun l : Fin (M + 1) => range (2 ^ (l : ℕ)))]
  · exact prod_congr rfl fun l _ => by rw [prod_const, card_range]
  · intro p l
    simp only [mem_range, mem_filter, mem_univ, true_and, and_true, Nat.size_le]
    refine ⟨fun h => h.2, fun h => ⟨h.trans_le (Nat.pow_le_pow_right two_pos (by omega)), h⟩⟩

end SpinCorrelations

end
