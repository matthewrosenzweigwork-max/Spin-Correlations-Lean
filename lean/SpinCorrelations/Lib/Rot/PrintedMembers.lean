module

public import SpinCorrelations.Lib.Rot.Instance
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

/-! Two displays of Section 3 with every printed member, for the rotations of the chain: line 1012 and lines 1088-1094. No theorem uses
this file. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory RotationSystem
open scoped Matrix.Norms.L2Operator

/-- The norm `‖T‖_{op→op}` of a linear map on the operators of the chain, for the operator norm on both sides (line 1079). -/
noncomputable def mapNorm {n : ℕ} (T : Module.End ℂ (Op n)) : ℝ := ‖LinearMap.toContinuousLinearMap T‖

/-- `‖T‖_{op→op}` is the least constant `M ≥ 0` with `‖T O‖ ≤ M ‖O‖` for all `O`. -/
theorem mapNorm_spec {n : ℕ} (T : Module.End ℂ (Op n)) :
    0 ≤ mapNorm T ∧ (∀ O, ‖T O‖ ≤ mapNorm T * ‖O‖) ∧ ∀ M : ℝ, 0 ≤ M → (∀ O, ‖T O‖ ≤ M * ‖O‖) → mapNorm T ≤ M :=
  ⟨norm_nonneg _, fun O => (LinearMap.toContinuousLinearMap T).le_opNorm O,
    fun _ hM h => (LinearMap.toContinuousLinearMap T).opNorm_le_bound hM h⟩

variable {n : ℕ} (F : WordFamily) {γ : ℝ}

/-- The display of line 1012 with every printed member, for the rotations of the chain and distinct intersecting word intervals `I`, `I'`:
`(U_I - 1)(U_{I'} - 1) = (U_I - 1) P_I P_{I'} (U_{I'} - 1) = 0`, because `U_I - 1 = (U_I - 1) P_I`, `U_{I'} - 1 = P_{I'} (U_{I'} - 1)` and
`P_I P_{I'} = 0` by (2.14). -/
theorem WordFamily.rot_overlap_chain (γ : ℝ) (ω : Disorder n) {I I' : Interval n} (hI : I.IsWordLength) (hI' : I'.IsWordLength)
    (hne : I ≠ I') (hd : ¬Disjoint I.sites I'.sites) :
    ((F.rot γ ω).U I - 1) * ((F.rot γ ω).U I' - 1) =
        ((F.rot γ ω).U I - 1) * wordProjAt n (I.wordSize hI) I.first (I.first_add_wordSize_le hI) *
          wordProjAt n (I'.wordSize hI') I'.first (I'.first_add_wordSize_le hI') * ((F.rot γ ω).U I' - 1) ∧
      ((F.rot γ ω).U I - 1) * wordProjAt n (I.wordSize hI) I.first (I.first_add_wordSize_le hI) *
          wordProjAt n (I'.wordSize hI') I'.first (I'.first_add_wordSize_le hI') * ((F.rot γ ω).U I' - 1) = 0 ∧
      ((F.rot γ ω).U I - 1) * wordProjAt n (I.wordSize hI) I.first (I.first_add_wordSize_le hI) = (F.rot γ ω).U I - 1 ∧
      wordProjAt n (I'.wordSize hI') I'.first (I'.first_add_wordSize_le hI') * ((F.rot γ ω).U I' - 1) = (F.rot γ ω).U I' - 1 ∧
      wordProjAt n (I.wordSize hI) I.first (I.first_add_wordSize_le hI) *
        wordProjAt n (I'.wordSize hI') I'.first (I'.first_add_wordSize_le hI') = 0 := by
  have h1 : ((F.rot γ ω).U I - 1) * wordProjAt n (I.wordSize hI) I.first (I.first_add_wordSize_le hI) = (F.rot γ ω).U I - 1 := by
    rw [(F.rot_U γ ω I).1 hI, rotAt_sub_one, wordProjAt_eq, ← wordAt_mul, mul_one]
  have h2 : wordProjAt n (I'.wordSize hI') I'.first (I'.first_add_wordSize_le hI') * ((F.rot γ ω).U I' - 1) =
      (F.rot γ ω).U I' - 1 := by
    rw [(F.rot_U γ ω I').1 hI', rotAt_sub_one, wordProjAt_eq, ← wordAt_mul, one_mul]
  have h3 : wordProjAt n (I.wordSize hI) I.first (I.first_add_wordSize_le hI) *
      wordProjAt n (I'.wordSize hI') I'.first (I'.first_add_wordSize_le hI') = 0 := by
    rw [I.sites_eq_block_wordSize hI, I'.sites_eq_block_wordSize hI'] at hd
    exact wordAt_mul_eq_zero _ (Interval.ne_places hI hI' hne) hd _
  refine ⟨?_, ?_, h1, h2, h3⟩
  · rw [h1, Matrix.mul_assoc, h2]
  · rw [Matrix.mul_assoc _ (wordProjAt _ _ _ _) (wordProjAt _ _ _ _), h3, Matrix.mul_zero, Matrix.zero_mul]

/-- (3.17), lines 1077-1080, in the norm `‖·‖_{op→op}` and in both directions of conjugation, for the rotations of the chain: if `I` is
good, `‖Δ_I‖ ≤ 2‖U_I - 1‖ ≤ 6 γ^{|I|/3}`. If `I` is not a word interval, `U_I = 1` and `Δ_I = 0`. -/
theorem WordFamily.rot_mapNorm_delta_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ω : Disorder n) {I : Interval n} (hI : ω ∉ badEvent γ I) :
    mapNorm ((F.rot γ ω).delta I) ≤ 2 * ‖(F.rot γ ω).U I - 1‖ ∧
      mapNorm ((F.rot γ ω).adj.delta I) ≤ 2 * ‖(F.rot γ ω).U I - 1‖ ∧
      2 * ‖(F.rot γ ω).U I - 1‖ ≤ 6 * γ ^ ((I.len : ℝ) / 3) := by
  refine ⟨(mapNorm_spec _).2.2 _ (by positivity) ((F.rot γ ω).norm_delta_le I), (mapNorm_spec _).2.2 _ (by positivity) fun O => ?_, ?_⟩
  · have := (F.rot γ ω).adj.norm_delta_le I O
    rwa [(F.rot γ ω).norm_adj_sub_one] at this
  · by_cases h : I.IsWordLength
    · linarith [F.rotation_near wordRotation hγ hγ8 ω I hI h]
    · rw [(F.rot_U γ ω I).2 h, sub_self, norm_zero, mul_zero]
      positivity

open Classical in
/-- The display of lines 1088-1094 with every printed member, for the rotations of the chain, `c = 1/6`, `𝓡` the union of the bad
intervals, `𝒜 ⊆ 𝒢` and `J = S_* ∪ ⋃_{I ∈ 𝒜} I`:
`γ^{-c|(J \ S) \ 𝓡|} ∏_{I ∈ 𝒜} ‖Δ_I‖_{op→op} ≤ ∏_{I ∈ 𝒜} 6γ^{(1/3-c)|I|} = ∏_{I ∈ 𝒜} 6γ^{|I|/6}`, in both directions of conjugation (`adj` is the one
of `U O U†`). -/
theorem WordFamily.rot_weight_mul_prod_mapNorm_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ω : Disorder n) (S : Interval n)
    {A : Finset (Interval n)} (hA : A ⊆ outerSet S (Finset.univ.filter fun I => ω ∈ badEvent γ I)) :
    γ ^ (-(1 / 6 * (uncovered (coveredSites (badEvent γ) ω)
          ((hullInterval S (Finset.univ.filter fun I => ω ∈ badEvent γ I) A).sites \ S.sites) : ℝ))) *
        ∏ I ∈ A, mapNorm ((F.rot γ ω).delta I) ≤ ∏ I ∈ A, 6 * γ ^ ((1 / 3 - 1 / 6 : ℝ) * (I.len : ℝ)) ∧
      γ ^ (-(1 / 6 * (uncovered (coveredSites (badEvent γ) ω)
          ((hullInterval S (Finset.univ.filter fun I => ω ∈ badEvent γ I) A).sites \ S.sites) : ℝ))) *
        ∏ I ∈ A, mapNorm ((F.rot γ ω).adj.delta I) ≤ ∏ I ∈ A, 6 * γ ^ ((1 / 3 - 1 / 6 : ℝ) * (I.len : ℝ)) ∧
      ∏ I ∈ A, 6 * γ ^ ((1 / 3 - 1 / 6 : ℝ) * (I.len : ℝ)) = ∏ I ∈ A, 6 * γ ^ ((I.len : ℝ) / 6) := by
  have hbad : ∀ I ∈ Finset.univ.filter (fun I : Interval n => ω ∈ badEvent γ I), I.sites ⊆ coveredSites (badEvent γ) ω := by
    intro I hI x hx
    rw [coveredSites, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, I, (Finset.mem_filter.1 hI).2, hx⟩
  have hgood : ∀ I ∈ A, ω ∉ badEvent γ I := fun I hI h =>
    (Finset.mem_filter.1 (hA hI)).2.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  have h1 := rpow_neg_le_prod hγ (hγ8.trans (by norm_num)) (c := 1 / 6) (by norm_num)
    ((F.rot γ ω).term_supported (S := S) SupportedIn.one hA hbad).2
  have key (f : Interval n → ℝ) (h0 : ∀ I, 0 ≤ f I) (hf : ∀ I ∈ A, f I ≤ 6 * γ ^ ((I.len : ℝ) / 3)) :
      γ ^ (-(1 / 6 * (uncovered (coveredSites (badEvent γ) ω)
          ((hullInterval S (Finset.univ.filter fun I => ω ∈ badEvent γ I) A).sites \ S.sites) : ℝ))) * ∏ I ∈ A, f I ≤
        ∏ I ∈ A, 6 * γ ^ ((1 / 3 - 1 / 6 : ℝ) * (I.len : ℝ)) := by
    calc _ ≤ (∏ I ∈ A, γ ^ (-(1 / 6 * (I.len : ℝ)))) * ∏ I ∈ A, 6 * γ ^ ((I.len : ℝ) / 3) :=
          mul_le_mul h1 (Finset.prod_le_prod₀ (fun I _ => h0 I) hf) (Finset.prod_nonneg fun I _ => h0 I)
            (Finset.prod_nonneg fun _ _ => by positivity)
      _ = _ := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun I _ => ?_
          rw [mul_left_comm, ← Real.rpow_add hγ]
          congr 2; ring
  refine ⟨key _ (fun I => (mapNorm_spec _).1) fun I hI => ?_, key _ (fun I => (mapNorm_spec _).1) fun I hI => ?_, ?_⟩
  · obtain ⟨h2, _, h4⟩ := F.rot_mapNorm_delta_le hγ hγ8 ω (hgood I hI)
    exact h2.trans h4
  · obtain ⟨_, h3, h4⟩ := F.rot_mapNorm_delta_le hγ hγ8 ω (hgood I hI)
    exact h3.trans h4
  · refine Finset.prod_congr rfl fun I _ => ?_
    congr 2; ring

end SpinCorrelations
