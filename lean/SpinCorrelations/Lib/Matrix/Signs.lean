module

public import SpinCorrelations.Definitions
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Fintype.BigOperators

/-! The enumeration `s^1, …, s^D` of the sign vectors with first coordinate `+1` (lines 480-484), for every `m ≥ 1`. -/

@[expose] public section

namespace SpinCorrelations

open Matrix

/-- The list behind `signSeq`. -/
noncomputable def signList (m : ℕ) : List (SignVec m) := signFirst m :: (signRest m ++ [signLast m])

theorem signSeq_eq_getD (m j : ℕ) : signSeq m j = (signList m).getD (j - 1) (signFirst m) := rfl

/-- The sign vectors with first coordinate `+1`. -/
def signHalf (m : ℕ) : Finset (SignVec m) := Finset.univ.filter fun s => ∀ i : Fin m, (i : ℕ) = 0 → s i = true

theorem mem_signHalf {m : ℕ} {s : SignVec m} : s ∈ signHalf m ↔ ∀ i : Fin m, (i : ℕ) = 0 → s i = true := by
  simp [signHalf]

theorem mem_signRest {m : ℕ} {s : SignVec m} :
    s ∈ signRest m ↔ s ∈ signHalf m ∧ s ≠ signFirst m ∧ s ≠ signLast m := by
  unfold signRest
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Finset.mem_sort, Finset.mem_filter] at ha
    exact ⟨mem_signHalf.2 ha.2.1, ha.2.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨toLex s, by rw [Finset.mem_sort, Finset.mem_filter]; exact ⟨Finset.mem_univ _, mem_signHalf.1 h1, h2⟩, rfl⟩

theorem nodup_signRest (m : ℕ) : (signRest m).Nodup := by
  unfold signRest
  exact (Finset.sort_nodup _ _).map ofLex.injective

theorem signFirst_mem (m : ℕ) : signFirst m ∈ signHalf m := mem_signHalf.2 fun _ _ => rfl

theorem signLast_mem (m : ℕ) : signLast m ∈ signHalf m :=
  mem_signHalf.2 fun i hi => by simp [signLast, hi]

theorem signFirst_ne_signLast {m : ℕ} (hm : 2 ≤ m) : signFirst m ≠ signLast m := fun h => by
  have := congrFun h ⟨1, hm⟩
  simp [signFirst, signLast] at this

theorem nodup_signList {m : ℕ} (hm : 2 ≤ m) : (signList m).Nodup := by
  unfold signList
  rw [List.nodup_cons, List.mem_append, List.mem_singleton, mem_signRest]
  refine ⟨fun h => h.elim (fun h => h.2.1 rfl) (signFirst_ne_signLast hm), ?_⟩
  refine (nodup_signRest m).append (List.nodup_singleton _) ?_
  intro x hx hx'
  exact (mem_signRest.1 hx).2.2 (List.mem_singleton.1 hx')

theorem mem_signList {m : ℕ} {s : SignVec m} : s ∈ signList m ↔ s ∈ signHalf m := by
  unfold signList
  rw [List.mem_cons, List.mem_append, List.mem_singleton, mem_signRest]
  constructor
  · rintro (rfl | h | rfl)
    exacts [signFirst_mem m, h.1, signLast_mem m]
  · intro h
    by_cases h1 : s = signFirst m
    · exact Or.inl h1
    by_cases h2 : s = signLast m
    · exact Or.inr (Or.inr h2)
    exact Or.inr (Or.inl ⟨h, h1, h2⟩)

theorem card_signHalf {m : ℕ} (hm : 1 ≤ m) : (signHalf m).card = 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have : signHalf (k + 1) = Fintype.piFinset (fun i : Fin (k + 1) => if i = 0 then {true} else Finset.univ) := by
    ext s
    rw [mem_signHalf, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  rw [this, Fintype.card_piFinset, Fin.prod_univ_succ]
  simp [Fin.succ_ne_zero]

theorem length_signList {m : ℕ} (hm : 2 ≤ m) : (signList m).length = 2 ^ (m - 1) := by
  rw [← card_signHalf (by omega), ← List.toFinset_card_of_nodup (nodup_signList hm)]
  congr 1
  ext s
  rw [List.mem_toFinset, mem_signList]

/-- `s^1, …, s^D` enumerates the sign vectors with first coordinate `+1`, once each (lines 480-484); here for every `m ≥ 1`. -/
theorem signSeq_bijOn_aux {m : ℕ} (hm : 1 ≤ m) :
    Set.BijOn (signSeq m) (Set.Icc 1 (2 ^ (m - 1))) {s | ∀ i : Fin m, (i : ℕ) = 0 → s i = true} := by
  rcases hm.eq_or_lt with rfl | hm
  · have h1 : signSeq 1 1 = signFirst 1 := rfl
    simp only [Nat.sub_self, pow_zero, Set.Icc_self]
    refine ⟨?_, Set.injOn_singleton _ _, ?_⟩
    · rintro _ rfl i _
      rw [h1]; rfl
    · intro s hs
      exact ⟨1, rfl, h1.trans (funext fun i => (hs i (by omega)).symm)⟩
  have hl := length_signList hm
  have key : ∀ j ∈ Set.Icc 1 (2 ^ (m - 1)), ∃ h : j - 1 < (signList m).length, signSeq m j = (signList m)[j - 1] := by
    intro j hj
    have h : j - 1 < (signList m).length := by rw [hl]; have := hj.1; have := hj.2; omega
    exact ⟨h, by rw [signSeq_eq_getD, List.getD_eq_getElem _ _ h]⟩
  refine ⟨fun j hj => ?_, fun i hi j hj hij => ?_, fun s hs => ?_⟩
  · obtain ⟨h, e⟩ := key j hj
    rw [e]
    exact mem_signHalf.1 (mem_signList.1 (List.getElem_mem h))
  · obtain ⟨h, e⟩ := key i hi
    obtain ⟨h', e'⟩ := key j hj
    rw [e, e', (nodup_signList hm).getElem_inj_iff] at hij
    have := hi.1; have := hj.1; omega
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem (mem_signList.2 (mem_signHalf.2 hs))
    have hk' : k + 1 ∈ Set.Icc 1 (2 ^ (m - 1)) := ⟨by omega, by omega⟩
    refine ⟨k + 1, hk', ?_⟩
    obtain ⟨_, e'⟩ := key _ hk'
    rw [e']; simpa using e

/-- `s^1 = (1,…,1)` and `s^D = (1,-1,1,…,1)`, (2.1), lines 480-483. -/
theorem signSeq_first_last_aux {m : ℕ} (hm : 2 ≤ m) :
    signSeq m 1 = signFirst m ∧ signSeq m (2 ^ (m - 1)) = signLast m := by
  refine ⟨rfl, ?_⟩
  have hl := length_signList hm
  have h : 2 ^ (m - 1) - 1 < (signList m).length := by
    rw [hl]; exact Nat.sub_lt (by positivity) one_pos
  have h2 : (signList m).length = (signRest m).length + 2 := by simp [signList]
  rw [signSeq_eq_getD, List.getD_eq_getElem _ _ h]
  have h3 : 2 ^ (m - 1) - 1 = (signRest m).length + 1 := by omega
  simp only [h3]
  simp [signList]

theorem signSeq_inj {m i j : ℕ} (hm : 1 ≤ m) (hi : i ∈ Set.Icc 1 (2 ^ (m - 1)))
    (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) : signSeq m i = signSeq m j ↔ i = j :=
  (signSeq_bijOn_aux hm).injOn.eq_iff hi hj

/-- No `s^i` is minus another `s^j`: the first coordinates differ. -/
theorem signSeq_ne_not {m i j : ℕ} (hm : 1 ≤ m) (hi : i ∈ Set.Icc 1 (2 ^ (m - 1)))
    (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) : signSeq m i ≠ fun k => !signSeq m j k := fun h => by
  have h1 := (signSeq_bijOn_aux hm).mapsTo hi ⟨0, hm⟩ rfl
  have h2 := (signSeq_bijOn_aux hm).mapsTo hj ⟨0, hm⟩ rfl
  rw [h] at h1
  simp [h2] at h1

/-- Every sign vector is some `s^j` or some `-s^j`. -/
theorem exists_signSeq {m : ℕ} (hm : 1 ≤ m) (s : SignVec m) :
    ∃ j ∈ Set.Icc 1 (2 ^ (m - 1)), s = signSeq m j ∨ s = fun k => !signSeq m j k := by
  cases h : s ⟨0, hm⟩
  · obtain ⟨j, hj, e⟩ := (signSeq_bijOn_aux hm).surjOn (a := fun k => !s k) fun i hi => by
      have : i = ⟨0, hm⟩ := Fin.ext hi
      simp [this, h]
    exact ⟨j, hj, Or.inr (by rw [e]; simp)⟩
  · obtain ⟨j, hj, e⟩ := (signSeq_bijOn_aux hm).surjOn (a := s) fun i hi => by
      have : i = ⟨0, hm⟩ := Fin.ext hi
      rw [this, h]
    exact ⟨j, hj, Or.inl e.symm⟩

end SpinCorrelations

end
