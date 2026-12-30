module

public import SpinCorrelations.Lib.Matrix.Dilation
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-! Ordered singular values of a square matrix; Weyl's inequality; the least one is `sMin` (lines 531-547). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The singular values of `M` in decreasing order, `sv M 0 ≥ sv M 1 ≥ …`; zero from `card ι` on. -/
noncomputable def sv (M : Matrix ι ι ℂ) (n : ℕ) : ℝ := (toEuclideanLin M).singularValues n

theorem sv_nonneg (M : Matrix ι ι ℂ) (n : ℕ) : 0 ≤ sv M n := LinearMap.singularValues_nonneg _ _

theorem sv_antitone (M : Matrix ι ι ℂ) : Antitone (sv M) := LinearMap.singularValues_antitone _

theorem isSymmetric_eigenvalues_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S T : E →ₗ[ℂ] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric) (h : S = T) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    hS.eigenvalues hn = hT.eigenvalues hn := by subst h; rfl

theorem sv_eq_sqrt_eigenvalues₀ (M : Matrix ι ι ℂ) (n : Fin (Fintype.card ι)) :
    sv M n = √((isHermitian_conjTranspose_mul_self M).eigenvalues₀ n) := by
  unfold sv IsHermitian.eigenvalues₀
  rw [LinearMap.singularValues_fin _ finrank_euclideanSpace]
  congr 1
  have h : LinearMap.adjoint (toEuclideanLin M) ∘ₗ toEuclideanLin M = toEuclideanLin (Mᴴ * M) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact (toLpLin_mul_same _ _ _).symm
  exact congrFun (isSymmetric_eigenvalues_congr _ (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self M)) h _) n

/-- The square roots of the eigenvalues of `M*M` are the ordered singular values. -/
theorem map_sqrt_eigenvalues (M : Matrix ι ι ℂ) :
    Finset.univ.val.map (fun i => √((isHermitian_conjTranspose_mul_self M).eigenvalues i)) =
      (Multiset.range (Fintype.card ι)).map (sv M) := by
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have h1 : (fun i => √((isHermitian_conjTranspose_mul_self M).eigenvalues i)) = (fun n : Fin (Fintype.card ι) => sv M n) ∘ e := by
    funext i
    rw [Function.comp_apply, sv_eq_sqrt_eigenvalues₀]; rfl
  have h2 : (Finset.univ : Finset ι).val.map e = (Finset.univ : Finset (Fin (Fintype.card ι))).val := by simp
  rw [h1, ← Multiset.map_map, h2, Fin.univ_val_map, List.ofFn_eq_map]
  change _ = ((List.range (Fintype.card ι)).map (sv M) : Multiset ℝ)
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- `s_min(M)` is the last singular value. -/
theorem sMin_eq_sv [Nonempty ι] (M : Matrix ι ι ℂ) : sMin M = sv M (Fintype.card ι - 1) := by
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have h1 : ∀ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i) = sv M (e i) := fun i => by
    rw [sv_eq_sqrt_eigenvalues₀]; rfl
  have hc : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos one_pos
  unfold sMin
  simp only [h1]
  refine le_antisymm ?_ (le_ciInf fun i => sv_antitone M (by have := (e i).2; omega))
  refine (ciInf_le ⟨0, ?_⟩ (e.symm ⟨_, hc⟩)).trans (by rw [Equiv.apply_symm_apply])
  rintro _ ⟨i, rfl⟩
  exact sv_nonneg _ _

/-- Weyl's inequality for singular values. -/
theorem abs_sv_sub_sv_le (A B : Matrix ι ι ℂ) (n : ℕ) : |sv A n - sv B n| ≤ ‖A - B‖ := by
  refine (LinearMap.abs_singularValues_sub_singularValues_le _ _ n).trans (le_of_eq ?_)
  rw [Matrix.l2_opNorm_def, ← map_sub]; rfl

theorem sv_conjTranspose (M : Matrix ι ι ℂ) : sv Mᴴ = sv M := by
  unfold sv
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- `s_min(M) = s_min(M*)`, line 545. -/
theorem sMin_conjTranspose [Nonempty ι] (M : Matrix ι ι ℂ) : sMin Mᴴ = sMin M := by
  rw [sMin_eq_sv, sMin_eq_sv, sv_conjTranspose]

/-- The variational bound `s_min(M) ‖u‖ ≤ ‖M u‖`, line 545. -/
theorem sMin_mul_norm_le [Nonempty ι] (M : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    sMin M * ‖u‖ ≤ ‖toEuclideanLin M u‖ := by
  rw [sMin_eq_sv]
  refine LinearMap.singularValues_mul_norm_le_norm_apply _ ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]
  intro i hi
  have h1 := i.2
  have h2 : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  simp only [Set.mem_ofPred_eq] at hi
  omega

theorem map_range_unique {D : ℕ} {f g : ℕ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (h : (Multiset.range D).map f = (Multiset.range D).map g) {n : ℕ} (hn : n < D) : f n = g n := by
  have h1 : (List.range D).map f = (List.range D).map g := by
    refine List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h1 h2 => le_antisymm h2 h1) ?_ ?_ (Multiset.coe_eq_coe.1 h)
    · exact (List.pairwise_lt_range (n := D)).map f fun a b hab => hf hab.le
    · exact (List.pairwise_lt_range (n := D)).map g fun a b hab => hg hab.le
  exact List.map_inj_left.1 h1 n (List.mem_range.2 hn)

end general

end SpinCorrelations

end
