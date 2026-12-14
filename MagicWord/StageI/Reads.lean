import MagicWord.StageI.Deep
import MagicWord.Universal

namespace MagicWord.StageI

variable {G : Type} [Group G]

/-- Evaluations of a test word at the four orientations of the surviving pair. -/
structure Reads (P : F Two) (X Y Z : G) : Prop where
  derived : P ∈ commutator (F Two)
  xy : ev X Y P = Z
  yx : ev Y X P = 1
  inv : ev X⁻¹ Y⁻¹ P = 1
  rev : ev Y⁻¹ X⁻¹ P = 1

end MagicWord.StageI
