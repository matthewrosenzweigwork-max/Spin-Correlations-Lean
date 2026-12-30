module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.wordList_pair`. -/
theorem Provider.wordList_pair {m : ℕ} (s : SignVec m) (j : Fin m) :
    (wordList s)[5 + 4 * (j : ℕ)]? = some (s j) ∧
      (wordList s)[6 + 4 * (j : ℕ)]? = some (!s j) := by
  have key : ∀ (L : List Bool) (i : ℕ) (hi : i < L.length) (E : List Bool),
      (L.flatMap (fun b => [b, !b, true, false]) ++ E)[4 * i]? = some L[i] ∧
        (L.flatMap (fun b => [b, !b, true, false]) ++ E)[4 * i + 1]? = some (!L[i]) := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons b L ih =>
      intro i hi E
      cases i with
      | zero => simp
      | succ i =>
        have := ih i (by simpa using hi) E
        simpa [Nat.mul_add, Nat.add_right_comm] using this
  have h := key (List.ofFn s) j (by simp) [true, false, false, false, false]
  have e1 : 5 + 4 * (j : ℕ) = 4 * (j : ℕ) + 5 := by omega
  have e2 : 6 + 4 * (j : ℕ) = 4 * (j : ℕ) + 1 + 5 := by omega
  rw [e1, e2]
  simpa [wordList] using h

end SpinCorrelations

end
