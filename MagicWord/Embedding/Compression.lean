import MagicWord.Embedding.CompressionModel
import MagicWord.Embedding.CompressionPrime
import MagicWord.Embedding.TwoGenerators
import Mathlib.Data.Fin.VecNotation

/-!
# Effective embedding in a two-generator group with seventeen relators

This supplies the input to §4.1 without assuming a bounded-relator embedding
theorem. First pass to two generators, then pack the relators in a six-generator
presentation, then pass back to two generators. The resulting embedding lands
in the derived group, so the preliminary enlargement of §6 is unnecessary.
-/

namespace MagicWord

variable {S T U : Type}

/-- Substitution composition, including reflection of the identity. -/
theorem Emb.trans {R : List (F S)} {Q : List (F T)} {P : List (F U)}
    {f : S → F T} {g : T → F U} (h : Emb R Q f) (k : Emb Q P g) :
    Emb R P (fun i => FreeGroup.lift g (f i)) where
  reflects w := by
    have e : FreeGroup.lift (fun i => FreeGroup.lift g (f i)) =
        (FreeGroup.lift g).comp (FreeGroup.lift f) := by
      ext i
      simp
    rw [e, MonoidHom.comp_apply, k.reflects, h.reflects]

namespace Embedding
namespace Compression

/-- The six-generator intermediate presentation. -/
def middle (R : List (F Two)) := rels R (q R.length) (g R.length)

theorem middle_embedding (R : List (F Two)) : Emb R (middle R) word := by
  let a := proj R x
  let b := proj R y
  have he : ev a b = proj R := by
    ext i
    cases i <;> simp [ev, a, b, x, y]
  have h : ∀ r ∈ R, ev a b r = 1 := by
    rw [he]
    exact fun _ hr => PresentedGroup.one_of_mem hr
  obtain ⟨j,u,v,t,s,hj,hm⟩ := realise (q_prime _) (g_unit R.length) a b h
  let d := FreeGroup.lift ![j a, j b, u, v, t, s]
  refine TwoGenerators.of_realisation ?_ j hj d ?_ ?_
  · let φ := proj (middle R)
    intro r hr
    have hφ := (satisfies φ R (q R.length) (g R.length)).mp
      (fun _ hr => PresentedGroup.one_of_mem hr)
    change φ (ev (FreeGroup.of 0) (FreeGroup.of 1) r) = 1
    rw [map_ev]
    exact forces (q_large R.length) (g_cycle R.length) hφ r hr
  · apply (satisfies d R _ _).mpr
    simp only [d, FreeGroup.lift_apply_of]
    exact hm
  · intro i
    cases i <;> simp only [d, word, Bool.false_eq_true, if_false, if_true,
      FreeGroup.lift_apply_of] <;> rfl

end Compression

variable [Encodable S]

/-- The two-generator output list for the given input. -/
def compress (R : List (F S)) : List (F Two) :=
  TwoGenerators.rels (Compression.middle (TwoGenerators.rels R))

/-- The word representing an input letter. It is independent of the relator list. -/
def encode (s : S) : F Two :=
  FreeGroup.lift (TwoGenerators.word (S := Compression.Alphabet))
    (FreeGroup.lift Compression.word (TwoGenerators.word s))

@[simp] theorem length_compress (R : List (F S)) :
    (compress R).length = 17 := by
  rw [compress, TwoGenerators.length_rels]
  rfl

/-- The effective embedding needed in §4.1. -/
theorem embedding (R : List (F S)) : Emb R (compress R) encode :=
  ((TwoGenerators.embedding R).trans (Compression.middle_embedding _)).trans
    (TwoGenerators.embedding _)

private theorem image_derived {G H : Type} [Group G] [Group H] (f : G →* H) {w : G}
    (hw : w ∈ commutator G) : f w ∈ commutator H := by
  have hh : (commutator G).map f ≤ commutator H := by
    rw [commutator_def, Subgroup.map_commutator, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  exact hh (Subgroup.mem_map_of_mem f hw)

/-- The image lies in the derived subgroup already at the word level. -/
theorem encode_mem (s : S) : encode s ∈ commutator (F Two) :=
  image_derived _ (image_derived _ (TwoGenerators.word_mem s))

end Embedding
end MagicWord
