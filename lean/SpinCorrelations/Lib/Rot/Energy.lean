module

public import SpinCorrelations.Lib.Rot.System
public import SpinCorrelations.Definitions
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! The diagonal form `U† H U = H_cl + ∑_I E_I`, and its splitting over the components of a set of sites. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

namespace RotationSystem

variable (R : RotationSystem n)

/-- Lines 1026-1035: for every collection `𝒜` of intervals, conjugation of `H_cl + ∑_I W_I`, `W_I = t_I V_I`, by
`∏_{I ∈ 𝒜} U_I` gives `H_cl + ∑_{I ∈ 𝒜} E_I + ∑_{I ∉ 𝒜} W_I`. The premises are lines 1015-1024. -/
theorem conj_prodOn_hamiltonian {Hcl : Op n} {W E : Interval n → Op n}
    (hE : ∀ I, (R.U I)ᴴ * (Hcl + W I) * R.U I = Hcl + E I)
    (hW : ∀ I J, I ≠ J → Commute (R.U J) (W I)) (hE' : ∀ I J, I ≠ J → Commute (R.U J) (E I))
    (s : Finset (Interval n)) :
    (R.prodOn s)ᴴ * (Hcl + ∑ I, W I) * R.prodOn s = Hcl + ∑ I ∈ s, E I + ∑ I ∈ sᶜ, W I := by
  have triv {A : Op n} {J : Interval n} (h : Commute (R.U J) A) : (R.U J)ᴴ * A * R.U J = A := by
    rw [Matrix.mul_assoc, ← h.eq, ← Matrix.mul_assoc, R.conjTranspose_mul_self, Matrix.one_mul]
  induction s using Finset.induction_on with
  | empty => simp [prodOn_empty]
  | insert J s hJ ih =>
    have hJ' : J ∈ sᶜ := Finset.mem_compl.2 hJ
    have e : (insert J s)ᶜ = sᶜ.erase J := by ext I; simp [Finset.mem_compl]
    rw [Finset.sum_insert hJ, e, R.prodOn_insert hJ, (R.commute_U_prodOn J s).eq, conjTranspose_mul]
    calc _ = (R.U J)ᴴ * ((R.prodOn s)ᴴ * (Hcl + ∑ I, W I) * R.prodOn s) * R.U J := by
          simp only [Matrix.mul_assoc]
      _ = (R.U J)ᴴ * ((Hcl + W J) + (∑ I ∈ s, E I + ∑ I ∈ sᶜ.erase J, W I)) * R.U J := by
          rw [ih, ← Finset.add_sum_erase _ _ hJ']; congr 2; abel
      _ = (Hcl + E J) + (∑ I ∈ s, E I + ∑ I ∈ sᶜ.erase J, W I) := by
          rw [Matrix.mul_add, Matrix.add_mul, hE J, triv]
          refine Commute.add_right (Commute.sum_right _ _ _ fun I hI => hE' I J ?_)
            (Commute.sum_right _ _ _ fun I hI => hW I J (Finset.ne_of_mem_erase hI))
          exact fun h => hJ (h ▸ hI)
      _ = _ := by abel

/-- Lines 1035-1038: `U† H_n U = H_cl + ∑_I E_I`, which is diagonal if `H_cl` and the `E_I` are. -/
theorem conj_total_hamiltonian {Hcl : Op n} {W E : Interval n → Op n}
    (hE : ∀ I, (R.U I)ᴴ * (Hcl + W I) * R.U I = Hcl + E I)
    (hW : ∀ I J, I ≠ J → Commute (R.U J) (W I)) (hE' : ∀ I J, I ≠ J → Commute (R.U J) (E I)) :
    (R.total)ᴴ * (Hcl + ∑ I, W I) * R.total = Hcl + ∑ I, E I ∧
      (Hcl.IsDiag → (∀ I, (E I).IsDiag) →
        ((R.total)ᴴ * (Hcl + ∑ I, W I) * R.total).IsDiag) := by
  have h := R.conj_prodOn_hamiltonian hE hW hE' Finset.univ
  rw [Finset.compl_univ, Finset.sum_empty, add_zero] at h
  refine ⟨h, fun h1 h2 => ?_⟩
  rw [total, h]
  intro i j hij
  rw [Matrix.add_apply, h1 hij, zero_add, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun I _ => h2 I hij

end RotationSystem

/-! ### Components -/

/-- Every interval contained in `𝓡` lies in exactly one component of `𝓡`. -/
theorem existsUnique_component {𝓡 : Finset (Fin n)} {I : Interval n} (hI : I.sites ⊆ 𝓡) :
    ∃! J : Interval n, IsComponent 𝓡 J ∧ I.sites ⊆ J.sites := by
  classical
  set s := Finset.univ.filter fun J : Interval n => I.sites ⊆ J.sites ∧ J.sites ⊆ 𝓡
  have hs : s.Nonempty := ⟨I, by simp [s, hI]⟩
  obtain ⟨J, hJ, hmax⟩ := s.exists_max_image (fun J => J.sites.card) hs
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hJ hmax
  refine ⟨J, ⟨⟨hJ.2, fun J' h h' => ?_⟩, hJ.1⟩, ?_⟩
  · have := Finset.eq_of_subset_of_card_le h (hmax J' ⟨hJ.1.trans h, h'⟩)
    have h1 := Interval.sites_subset.1 this.le
    have h2 := Interval.sites_subset.1 this.ge
    exact Interval.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro K ⟨hK, hIK⟩
    have hx := I.first_mem_sites
    have hnd : (J.first : ℕ) ≤ K.last ∧ (K.first : ℕ) ≤ J.last := by
      have h1 := Interval.mem_sites.1 (hJ.1 hx)
      have h2 := Interval.mem_sites.1 (hIK hx)
      omega
    have hJl : (J.first : ℕ) ≤ J.last := J.le
    have hKl : (K.first : ℕ) ≤ K.last := K.le
    let L : Interval n := ⟨min J.first K.first, max J.last K.last,
      (min_le_left _ _).trans (J.le.trans (le_max_left _ _))⟩
    have hL : L.sites = J.sites ∪ K.sites := by
      ext x
      simp only [L, Finset.mem_union, Interval.mem_sites, Fin.val_min, Fin.val_max]
      omega
    have hLR : L.sites ⊆ 𝓡 := hL ▸ Finset.union_subset hJ.2 hK.1
    have e1 : L = K := hK.2 L (hL ▸ Finset.subset_union_right) hLR
    have hle : J.sites ⊆ K.sites := e1 ▸ hL ▸ Finset.subset_union_left
    have := Finset.eq_of_subset_of_card_le hle (hmax K ⟨hJ.1.trans hle, hK.1⟩)
    have h1 := Interval.sites_subset.1 this.le
    have h2 := Interval.sites_subset.1 this.ge
    exact Interval.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Every site of `𝓡` lies in exactly one component of `𝓡`. -/
theorem existsUnique_component_mem {𝓡 : Finset (Fin n)} {x : Fin n} (hx : x ∈ 𝓡) :
    ∃! J : Interval n, IsComponent 𝓡 J ∧ x ∈ J.sites := by
  have h : (⟨x, x, le_rfl⟩ : Interval n).sites = {x} := by simp [Interval.sites]
  simpa [h] using existsUnique_component (𝓡 := 𝓡) (I := ⟨x, x, le_rfl⟩) (by simpa [h] using hx)

open Classical in
/-- Lines 1040-1043: an interval contained in `𝓡` lies in exactly one component, so a sum of site terms and
interval terms splits into the site terms off `𝓡`, one operator `D_J` for each component `J` (the terms with site or interval
in `J`), and the terms with `I ⊄ 𝓡`. -/
theorem sum_split_components {M : Type*} [AddCommMonoid M] (𝓡 : Finset (Fin n)) (h : Fin n → M)
    (F : Interval n → M) :
    ∑ x, h x + ∑ I, F I = ∑ x : Fin n with x ∉ 𝓡, h x +
      ∑ J : Interval n with IsComponent 𝓡 J,
        (∑ x ∈ J.sites, h x + ∑ I : Interval n with I.sites ⊆ J.sites, F I) +
      ∑ I : Interval n with ¬I.sites ⊆ 𝓡, F I := by
  have e1 : ∑ x ∈ 𝓡, h x =
      ∑ J : Interval n with IsComponent 𝓡 J, ∑ x ∈ J.sites, h x := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => (existsUnique_component_mem hx).exists, fun ⟨J, hJ, hx⟩ => hJ.1 hx⟩
    · intro J hJ K hK hne
      rw [Function.onFun, Finset.disjoint_left]
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hJ hK
      exact fun x hx hx' => hne ((existsUnique_component_mem (hJ.1 hx)).unique ⟨hJ, hx⟩ ⟨hK, hx'⟩)
  have e2 : ∑ I : Interval n with I.sites ⊆ 𝓡, F I =
      ∑ J : Interval n with IsComponent 𝓡 J, ∑ I : Interval n with I.sites ⊆ J.sites, F I := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext I
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => (existsUnique_component hx).exists, fun ⟨J, hJ, hx⟩ => hx.trans hJ.1⟩
    · intro J hJ K hK hne
      rw [Function.onFun, Finset.disjoint_left]
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hJ hK
      intro I hx hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      exact hne ((existsUnique_component (hx.trans hJ.1)).unique ⟨hJ, hx⟩ ⟨hK, hx'⟩)
  rw [Finset.sum_add_distrib, ← e1, ← e2,
    ← Finset.sum_filter_not_add_sum_filter Finset.univ (fun x => x ∈ 𝓡) h,
    ← Finset.sum_filter_not_add_sum_filter Finset.univ (fun I : Interval n => I.sites ⊆ 𝓡) F]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  abel

end SpinCorrelations
