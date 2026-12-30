module

public import SpinCorrelations.Lib.Matrix.GramSchmidt

/-! The rank of a diagonal entry (increasing order, ties broken by an enumeration of the index set) and the eigenvalue of the same rank
(lines 960-964, 970-972). Mathlib orders eigenvalues decreasingly, so the ranks are reversed. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- `d_{s'}` comes before `d_s`: it is smaller, or equal with `s'` earlier in the enumeration `e`. -/
def Before (d : ι → ℝ) (e : ι ≃ Fin (Fintype.card ι)) (s' s : ι) : Prop := d s' < d s ∨ (d s' = d s ∧ e s' < e s)

open Classical in
/-- The number of entries before `d_s` in the increasing order with ties broken by `e`. -/
noncomputable def rankOf (d : ι → ℝ) (e : ι ≃ Fin (Fintype.card ι)) (s : ι) : ℕ := (Finset.univ.filter fun s' => Before d e s' s).card

variable (d : ι → ℝ) (e : ι ≃ Fin (Fintype.card ι))

theorem not_before_self (s : ι) : ¬Before d e s s := by simp [Before]

theorem Before.trans {d : ι → ℝ} {e : ι ≃ Fin (Fintype.card ι)} {a b c : ι} (h1 : Before d e a b) (h2 : Before d e b c) : Before d e a c := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

theorem before_total {a b : ι} (h : a ≠ b) : Before d e a b ∨ Before d e b a := by
  rcases lt_trichotomy (d a) (d b) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_gt_of_ne fun h2 => h (e.injective h2) with h2 | h2
    exacts [Or.inl (Or.inr ⟨h1, h2⟩), Or.inr (Or.inr ⟨h1.symm, h2⟩)]
  · exact Or.inr (Or.inl h1)

theorem rankOf_lt_card (s : ι) : rankOf d e s < Fintype.card ι := by
  classical
  refine Finset.card_lt_univ_of_notMem (x := s) ?_
  simp [not_before_self]

theorem rankOf_lt_of_before {d : ι → ℝ} {e : ι ≃ Fin (Fintype.card ι)} {a b : ι} (h : Before d e a b) : rankOf d e a < rankOf d e b := by
  classical
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun h' => ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.trans h⟩
  · exact not_before_self d e a (Finset.mem_filter.1 (h' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))).2

/-- The position of `s` in the decreasing order (Mathlib's order of eigenvalues): the reversed rank. -/
noncomputable def revRank (s : ι) : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1 - rankOf d e s, by have := rankOf_lt_card d e s; omega⟩

theorem revRank_injective : Function.Injective (revRank d e) := fun a b h => by
  by_contra hne
  have h1 := congrArg Fin.val h
  have ha := rankOf_lt_card d e a
  have hb := rankOf_lt_card d e b
  simp only [revRank] at h1
  rcases before_total d e hne with h2 | h2
  · have := rankOf_lt_of_before h2; omega
  · have := rankOf_lt_of_before h2; omega

theorem revRank_bijective : Function.Bijective (revRank d e) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨revRank_injective d e, by simp⟩

theorem le_of_revRank_le {a b : ι} (h : revRank d e a ≤ revRank d e b) : d b ≤ d a := by
  by_contra hlt
  push Not at hlt
  have h1 := rankOf_lt_of_before (d := d) (e := e) (Or.inl hlt : Before d e a b)
  have ha := rankOf_lt_card d e a
  have hb := rankOf_lt_card d e b
  have h2 : Fintype.card ι - 1 - rankOf d e a ≤ Fintype.card ι - 1 - rankOf d e b := h
  omega

theorem antitone_fin_unique {n : ℕ} {f g : Fin n → ℝ} (hf : Antitone f) (hg : Antitone g)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  rw [Fin.univ_val_map, Fin.univ_val_map] at h
  refine List.ofFn_injective (List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h1 h2 => le_antisymm h2 h1) ?_ ?_ (Multiset.coe_eq_coe.1 h))
  · exact List.pairwise_ofFn.2 fun i j hij => hf hij.le
  · exact List.pairwise_ofFn.2 fun i j hij => hg hij.le

variable [DecidableEq ι]

omit [Fintype ι] in
theorem isHermitian_diagonal_ofReal : (diagonal fun s => (d s : ℂ)).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal _)

/-- The eigenvalue of `diag(d)` with the rank of `d_s` is `d_s`. -/
theorem eigenvalues₀_diagonal_revRank (s : ι) : (isHermitian_diagonal_ofReal d).eigenvalues₀ (revRank d e s) = d s := by
  let r : ι ≃ Fin (Fintype.card ι) := Equiv.ofBijective _ (revRank_bijective d e)
  have h : (isHermitian_diagonal_ofReal d).eigenvalues₀ = fun k => d (r.symm k) := by
    refine antitone_fin_unique (IsHermitian.eigenvalues₀_antitone _) (fun a b hab => le_of_revRank_le d e ?_) ?_
    · change r (r.symm a) ≤ r (r.symm b)
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · have h1 := (isHermitian_diagonal_ofReal d).roots_charpoly_eq_eigenvalues₀
      have h2 : (diagonal fun s => (d s : ℂ)).charpoly.roots = Finset.univ.val.map fun s => (d s : ℂ) := by
        rw [charpoly_diagonal]
        have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun s => (d s : ℂ))
        rwa [Multiset.map_map] at this
      have h3 := congrArg (Multiset.map Complex.re) (h1.symm.trans h2)
      rw [Multiset.map_map, Multiset.map_map] at h3
      have h4 : (Finset.univ : Finset (Fin (Fintype.card ι))).val = (Finset.univ : Finset ι).val.map r := by
        simp
      refine (show _ = _ from h3).trans ?_
      rw [h4, Multiset.map_map]
      refine Multiset.map_congr rfl fun s _ => ?_
      simp
  rw [h]
  exact congrArg d (r.symm_apply_apply s)

omit [DecidableEq ι] in
theorem measurable_revRank {Ω : Type*} [MeasurableSpace Ω] {d : Ω → ι → ℝ} (hd : ∀ s, Measurable fun ω => d ω s) (s : ι) :
    Measurable fun ω => revRank (d ω) e s := by
  classical
  have h1 : Measurable fun ω => rankOf (d ω) e s := by
    unfold rankOf
    simp only [Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun s' _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt (hd s') (hd s)).union ((measurableSet_eq_fun (hd s') (hd s)).inter (MeasurableSet.const _))
  refine measurable_to_countable' fun k => ?_
  have h2 : (fun ω => revRank (d ω) e s) ⁻¹' {k} = (fun ω => rankOf (d ω) e s) ⁻¹' {j | Fintype.card ι - 1 - j = k} := by
    ext ω; simp [revRank, Fin.ext_iff]
  rw [h2]
  exact h1 (MeasurableSet.of_discrete)

end SpinCorrelations

end
