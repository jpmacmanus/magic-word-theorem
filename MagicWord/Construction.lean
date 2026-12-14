import MagicWord.Embedding.Bound
import MagicWord.StageI.Words
import MagicWord.StageII.Words
import MagicWord.StageIII.Construction

/-!
# The three words

The input alphabet is encodable. For a presentation on n generators take
`S := Fin n`. Words are elements of Mathlib's free group. In particular these
definitions make no choices in the presented group, and take no decision
procedure for its word problem as an argument.
-/

namespace MagicWord

variable {S : Type} [Encodable S]

/-- Section 4.1 and Construction 4.5. -/
def clever (R : List (F S)) (W : F S) : F I :=
  StageI.W1 (Embedding.compress R) (FreeGroup.lift Embedding.encode W)

/-- Construction 5.3. -/
def uncanny (R : List (F S)) (W : F S) : F Two :=
  StageII.Phi (clever R W)

/-- Construction 6.3. The sign appears only in the presentation. -/
def magicWord (R : List (F S)) (W : F S) : F Two :=
  StageIII.magic StageII.U (uncanny R W)

end MagicWord
