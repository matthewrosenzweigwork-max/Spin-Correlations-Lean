module

public import SpinCorrelations.Lib.Rot.Support
public import SpinCorrelations.Lib.Rot.Series
public import SpinCorrelations.Lib.Rot.CovBasic
public import SpinCorrelations.Definitions
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! Commuting rotations on word intervals, for one realization of the disorder. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Helper: the rotations `U_I` of Section 3 for one realization of the disorder, indexed by all
intervals (`U_I = 1` unless `I` is a word interval), and the predicate `occ I σ`: "`σ` has a word on `I`". The fields are
the properties used in Section 3: unitarity, support, (2.14) in the form `(U_I - 1)(U_J - 1) = 0`, and
`U_I|σ⟩ = |σ⟩` if `σ` has no word on `I`. They are supplied by lines 960-975, 583-594 and 639-649. -/
structure RotationSystem (n : ℕ) where
  /-- The rotation on `I`. -/
  U : Interval n → Op n
  /-- `σ` has a word on `I`. -/
  occ : Interval n → Config n → Prop
  unitary : ∀ I, U I ∈ unitaryGroup (Config n) ℂ
  supported : ∀ I, SupportedIn I.sites (U I)
  overlap : ∀ I J, I ≠ J → ¬Disjoint I.sites J.sites → (U I - 1) * (U J - 1) = 0
  trivial : ∀ I, ¬I.IsWordLength → U I = 1
  occ_wordLength : ∀ I σ, occ I σ → I.IsWordLength
  fix : ∀ I σ, ¬occ I σ → U I *ᵥ ket σ = ket σ
  occ_disjoint : ∀ σ I J, occ I σ → occ J σ → I ≠ J → Disjoint I.sites J.sites

namespace RotationSystem

variable (R : RotationSystem n)

theorem conjTranspose_mul_self (I : Interval n) : (R.U I)ᴴ * R.U I = 1 :=
  mem_unitaryGroup_iff'.1 (R.unitary I)

theorem mul_conjTranspose_self (I : Interval n) : R.U I * (R.U I)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 (R.unitary I)

/-- Lines 1009-1013: rotations on disjoint intervals commute, and for distinct intersecting intervals
`(U_I - 1)(U_J - 1) = 0` in both orders, so any two rotations commute and `∏_I U_I` needs no order. -/
theorem commute (I J : Interval n) : Commute (R.U I) (R.U J) := by
  by_cases h : I = J
  · rw [h]
  by_cases hd : Disjoint I.sites J.sites
  · exact (R.supported I).commute hd (R.supported J)
  · have h1 := R.overlap I J h hd
    have h2 := R.overlap J I (Ne.symm h) fun h' => hd h'.symm
    have e1 : R.U I * R.U J = (R.U I - 1) * (R.U J - 1) + R.U I + R.U J - 1 := by noncomm_ring
    have e2 : R.U J * R.U I = (R.U J - 1) * (R.U I - 1) + R.U I + R.U J - 1 := by noncomm_ring
    rw [Commute, SemiconjBy, e1, e2, h1, h2]

/-- The adjoint rotations `U_I†` have the same properties. -/
noncomputable def adj : RotationSystem n where
  U I := (R.U I)ᴴ
  occ := R.occ
  unitary I := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact R.conjTranspose_mul_self I
  supported I := (R.supported I).conjTranspose
  overlap I J h hd := by
    have := congrArg Matrix.conjTranspose (R.overlap J I (Ne.symm h) fun h' => hd h'.symm)
    simpa using this
  trivial I h := by rw [R.trivial I h, conjTranspose_one]
  occ_wordLength := R.occ_wordLength
  fix I σ h := by
    conv_lhs => rw [← R.fix I σ h]
    rw [mulVec_mulVec, R.conjTranspose_mul_self, one_mulVec]
  occ_disjoint := R.occ_disjoint

/-- The product of the rotations with index in `s`, in any order. -/
noncomputable def prodOn (s : Finset (Interval n)) : Op n :=
  s.noncommProd R.U fun I _ J _ _ => R.commute I J

/-- `U = ∏_I U_I`, line 1007. -/
noncomputable def total : Op n := R.prodOn Finset.univ

theorem prodOn_empty : R.prodOn ∅ = 1 := Finset.noncommProd_empty _ _

theorem prodOn_insert {s : Finset (Interval n)} {I : Interval n} (h : I ∉ s) :
    R.prodOn (insert I s) = R.U I * R.prodOn s := Finset.noncommProd_insert_of_notMem _ _ _ _ h

theorem prodOn_union {s t : Finset (Interval n)} (h : Disjoint s t) :
    R.prodOn (s ∪ t) = R.prodOn s * R.prodOn t := Finset.noncommProd_union_of_disjoint h _ _

/-- What commutes with every factor commutes with the product. -/
theorem commute_prodOn {s : Finset (Interval n)} {A : Op n} (h : ∀ I ∈ s, Commute A (R.U I)) :
    Commute A (R.prodOn s) := Finset.noncommProd_commute _ _ _ _ h

theorem commute_U_prodOn (I : Interval n) (s : Finset (Interval n)) :
    Commute (R.U I) (R.prodOn s) := R.commute_prodOn fun J _ => R.commute I J

theorem commute_prodOn_prodOn (s t : Finset (Interval n)) :
    Commute (R.prodOn s) (R.prodOn t) :=
  R.commute_prodOn fun J _ => (R.commute_U_prodOn J s).symm

theorem prodOn_unitary (s : Finset (Interval n)) : R.prodOn s ∈ unitaryGroup (Config n) ℂ :=
  Submonoid.noncommProd_mem _ _ _ _ fun I _ => R.unitary I

theorem prodOn_conjTranspose_mul (s : Finset (Interval n)) : (R.prodOn s)ᴴ * R.prodOn s = 1 :=
  mem_unitaryGroup_iff'.1 (R.prodOn_unitary s)

theorem prodOn_mul_conjTranspose (s : Finset (Interval n)) : R.prodOn s * (R.prodOn s)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 (R.prodOn_unitary s)

theorem adj_prodOn (s : Finset (Interval n)) : R.adj.prodOn s = (R.prodOn s)ᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prodOn_empty]
  | insert I s h ih =>
    rw [prodOn_insert _ h, prodOn_insert _ h, ih, (R.commute_U_prodOn I s).eq,
      conjTranspose_mul]
    rfl

/-- Rotations on intervals contained in `S` have a product supported in `S`. -/
theorem prodOn_supported {s : Finset (Interval n)} {S : Finset (Fin n)}
    (h : ∀ I ∈ s, I.sites ⊆ S) : SupportedIn S (R.prodOn s) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prodOn_empty]; exact SupportedIn.one
  | insert I s hI ih =>
    rw [prodOn_insert _ hI]
    exact ((R.supported I).mono (h I (Finset.mem_insert_self I s))).mul
      (ih fun J hJ => h J (Finset.mem_insert_of_mem hJ))

/-- Lines 1058-1060: rotations on intervals disjoint from the support of `O` cancel in `U† O U`; with
`R.adj` for `R` this is the statement for `U O U†`. -/
theorem conj_prodOn_of_disjoint {s : Finset (Interval n)} {S : Finset (Fin n)} {O : Op n}
    (hO : SupportedIn S O) (h : ∀ I ∈ s, Disjoint I.sites S) :
    (R.prodOn s)ᴴ * O * R.prodOn s = O := by
  have : Commute O (R.prodOn s) := R.commute_prodOn fun I hI => hO.commute (h I hI).symm (R.supported I)
  rw [Matrix.mul_assoc, this.eq, ← Matrix.mul_assoc, prodOn_conjTranspose_mul, Matrix.one_mul]

theorem conj_total {S : Finset (Fin n)} {O : Op n} (hO : SupportedIn S O)
    {s : Finset (Interval n)} (h : ∀ I ∉ s, Disjoint I.sites S) :
    (R.total)ᴴ * O * R.total = (R.prodOn s)ᴴ * O * R.prodOn s := by
  classical
  have e : R.total = R.prodOn sᶜ * R.prodOn s := by
    rw [← R.prodOn_union (disjoint_compl_left), total]
    congr 1
    ext I
    simp
  rw [e, conjTranspose_mul]
  calc _ = (R.prodOn s)ᴴ * ((R.prodOn sᶜ)ᴴ * O * R.prodOn sᶜ) * R.prodOn s := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [R.conj_prodOn_of_disjoint hO fun I hI => h I (Finset.mem_compl.1 hI)]

/-- First part, lines 1126-1128: `U_I|σ⟩ = |σ⟩` unless `σ` has a word on `I`, so only the words
of `σ` contribute to `U|σ⟩`. -/
theorem prodOn_mulVec_ket (s : Finset (Interval n)) (σ : Config n) [DecidablePred fun I => R.occ I σ] :
    R.prodOn s *ᵥ ket σ = R.prodOn (s.filter fun I => R.occ I σ) *ᵥ ket σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert I s hI ih =>
    by_cases ho : R.occ I σ
    · rw [Finset.filter_insert, ite_eq_left ho, prodOn_insert _ hI,
        prodOn_insert _ (by simp [hI]), ← mulVec_mulVec, ih, mulVec_mulVec]
    · rw [Finset.filter_insert, ite_eq_right ho, prodOn_insert _ hI, (R.commute_U_prodOn I s).eq,
        ← mulVec_mulVec, R.fix I σ ho, ih]

end RotationSystem

end SpinCorrelations
