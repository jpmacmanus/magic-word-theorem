import MagicWord

/-!
# An independent statement of Theorem 6.2

Only the final word-producing function is taken from the project in the
statement below. The two group presentations, commutator, central extension,
quantification over signs and order bound are written out using Mathlib.
No decision procedure for equality in the input group is an argument.
-/

namespace Referee

abbrev Word (n : ℕ) := List (Fin n × Bool)

def relations (neg : Bool) (V : FreeGroup Bool) : Set (FreeGroup Bool) :=
  let a : FreeGroup Bool := FreeGroup.of false
  let b : FreeGroup Bool := FreeGroup.of true
  {r | r ∈ [b⁻¹ * a ^ 488 * b * (if neg then (a ^ 487)⁻¹ else a ^ 487)⁻¹,
           V⁻¹ * b⁻¹ * V * b]}

/-- A single word, independent of the sign, given by a total function on
finite lists of signed letters. In a letter the second entry true means
positive. In the choice of parser, true means the negative sign. -/
def output {n : ℕ} (R : List (Word n)) (W : Word n) : List (Bool × Bool) :=
  MagicWord.Program.expand (MagicWord.Program.algorithm R W)

set_option maxRecDepth 8000 in
theorem theorem_6_2 {n : ℕ} (R : List (Word n)) (W : Word n) :
    let input := {r : FreeGroup (Fin n) | r ∈ R.map FreeGroup.mk}
    let w := PresentedGroup.mk input (FreeGroup.mk W)
    let V := FreeGroup.mk (output R W)
    V ∈ commutator (FreeGroup Bool) ∧
    ∀ neg : Bool,
      let target := relations neg V
      let v := PresentedGroup.mk target V
      (w = 1 → v = 1) ∧
      (w ≠ 1 →
        (∃ (L : Subgroup (PresentedGroup target)) (π : L →* PresentedGroup input),
          Function.Surjective π ∧ π.ker ≤ Subgroup.center L) ∧
        ∀ k : ℕ, 0 < k → k < 487 → v ^ k ≠ 1) := by
  dsimp only [output]
  rw [MagicWord.Program.expand_algorithm]
  exact MagicWord.magicWordTheorem (R.map FreeGroup.mk) (FreeGroup.mk W)

end Referee

#print axioms Referee.theorem_6_2
#print axioms MagicWord.magicWordTheorem
#print axioms MagicWord.magicWordDivisibility
#print axioms MagicWord.uncannyWordTheorem
#print axioms MagicWord.cleverWordTheorem
#print axioms MagicWord.Embedding.inclusion_injective
#print axioms MagicWord.Embedding.inclusion_le
#print axioms MagicWord.Embedding.padded_embedding
#print axioms MagicWord.StageI.gamma_iff
#print axioms MagicWord.Program.correct
#print axioms MagicWord.Program.expand_algorithm
