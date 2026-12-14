import MagicWord.Embedding.Bound
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The embedding of §4.1 on finite lists of signed letters

This file can be checked separately from the three word constructions.
Both output lists and the generator substitution are computable. The
statement uses only Mathlib notions for the resulting group homomorphism.
-/

namespace EmbeddingCheck

abbrev Input (n : ℕ) := List (Fin n × Bool)
abbrev Output := List (Bool × Bool)

def relators {n : ℕ} (R : List (Input n)) : List Output :=
  (MagicWord.Embedding.compress (R.map FreeGroup.mk)).map FreeGroup.toWord

def letters {n : ℕ} (i : Fin n) : Output :=
  (MagicWord.Embedding.encode i).toWord

def padded {n : ℕ} (R : List (Input n)) : List Output :=
  relators R ++ List.replicate 9 []

/-- The output words induce an embedding whose image lies in the derived subgroup. -/
def Embeds {n : ℕ} (R : List (Input n)) (Q : List Output) : Prop :=
  let source := {r : FreeGroup (Fin n) | r ∈ R.map FreeGroup.mk}
  let target := {r : FreeGroup Bool | r ∈ Q.map FreeGroup.mk}
  ∃ f : PresentedGroup source →* PresentedGroup target,
    Function.Injective f ∧ f.range ≤ commutator (PresentedGroup target) ∧
    ∀ i, f (PresentedGroup.mk source (FreeGroup.of i)) =
      PresentedGroup.mk target (FreeGroup.mk (letters i))

open MagicWord MagicWord.Embedding

private theorem on_lists {n : ℕ} (R : List (Input n)) (Q : List Output)
    (h : Emb (R.map FreeGroup.mk) (Q.map FreeGroup.mk) encode) : Embeds R Q := by
  refine ⟨h.hom, h.hom_injective, h.hom_le encode_mem, fun i => ?_⟩
  rw [letters, FreeGroup.mk_toWord]
  exact (h.hom_proj (FreeGroup.of i)).trans (congrArg (proj _) FreeGroup.lift_apply_of)

private theorem read_relators {n : ℕ} (R : List (Input n)) :
    (relators R).map FreeGroup.mk = compress (R.map FreeGroup.mk) := by
  simp [relators, List.map_map, Function.comp_def, FreeGroup.mk_toWord]

theorem seventeen {n : ℕ} (R : List (Input n)) :
    (relators R).length = 17 ∧ Embeds R (relators R) := by
  refine ⟨by simp [relators], on_lists _ _ ?_⟩
  rw [read_relators]
  exact embedding _

theorem twenty_six {n : ℕ} (R : List (Input n)) :
    (padded R).length = 26 ∧ Embeds R (padded R) := by
  refine ⟨by simp [padded, (seventeen R).1], on_lists _ _ ?_⟩
  rw [padded, List.map_append, read_relators, List.map_replicate]
  exact padded_embedding _

end EmbeddingCheck

#print axioms EmbeddingCheck.seventeen
#print axioms EmbeddingCheck.twenty_six
