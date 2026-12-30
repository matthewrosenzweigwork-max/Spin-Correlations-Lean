module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.WordList_pair

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- In a word, `s_j` and `-s_j` sit at the offsets `5 + 4(j-1)` and `6 + 4(j-1)` (lines 572-578);
here `j` is `0`-based. -/
theorem wordList_pair {m : ℕ} (s : SignVec m) (j : Fin m) :
    (wordList s)[5 + 4 * (j : ℕ)]? = some (s j) ∧
      (wordList s)[6 + 4 * (j : ℕ)]? = some (!s j) :=
  by exact SpinCorrelations.Provider.wordList_pair s j

end SpinCorrelations

end
