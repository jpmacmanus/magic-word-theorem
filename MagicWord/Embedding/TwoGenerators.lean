import MagicWord.Basic
import MagicWord.Embedding.TwoGeneratorsModel
import Mathlib.Logic.Encodable.Basic

/-!
# Effective reduction to two generators (§4.1)

For an encodable alphabet the substitution below is completely explicit.
It sends each defining relator to one defining relator. The auxiliary
permutation model proves injectivity without an HNN normal form theorem.
-/

namespace MagicWord.Embedding.TwoGenerators

variable {S T G : Type} [Group G] {R : List (F S)} {Q : List (F T)} {f : S → F T}

/-- A homomorphism killing the relators kills their normal closure. -/
theorem kills (d : F S →* G) (hd : ∀ r ∈ R, d r = 1) {w : F S}
    (hw : proj R w = 1) : d w = 1 := by
  have h : Subgroup.normalClosure {r | r ∈ R} ≤ d.ker :=
    Subgroup.normalClosure_le_normal fun r hr => MonoidHom.mem_ker.mpr (hd r hr)
  exact MonoidHom.mem_ker.mp (h (PresentedGroup.mk_eq_one_iff.mp hw))

/-- Agreement on the encoded letters suffices for agreement on all words. -/
theorem eval_subst (ι : FP R →* G) (d : F T →* G)
    (hf : ∀ s, d (f s) = ι (proj R (FreeGroup.of s))) (w : F S) :
    d (FreeGroup.lift f w) = ι (proj R w) := by
  suffices d.comp (FreeGroup.lift f) = ι.comp (proj R) from DFunLike.congr_fun this w
  ext s
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hf]

/-- To show that a substitution induces an embedding, check the source
relators in the target and exhibit a model of the target in which the
source letters act as a faithful copy of the source group. -/
theorem of_realisation (h : ∀ r ∈ R, proj Q (FreeGroup.lift f r) = 1)
    (ι : FP R →* G) (hi : Function.Injective ι) (d : F T →* G)
    (hd : ∀ r ∈ Q, d r = 1) (hf : ∀ s, d (f s) = ι (proj R (FreeGroup.of s))) :
    Emb R Q f where
  reflects w := by
    constructor
    · intro hw
      apply hi
      rw [map_one, ← eval_subst ι d hf]
      exact kills d hd hw
    · exact kills ((proj Q).comp (FreeGroup.lift f)) h

variable [Encodable S]

/-- The substitution uses one distinct positive odd shift per generator. -/
def word (s : S) : F Two := br (cj y (x ^ (2 * Encodable.encode s + 1))) y

open scoped commutatorElement in
theorem word_mem (s : S) : word s ∈ commutator (F Two) := by
  set a := cj y (x ^ (2 * Encodable.encode s + 1))
  have h : ⁅a⁻¹, y⁻¹⁆ ∈ commutator (F Two) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  simpa only [commutatorElement_def, inv_inv] using h

def rels (R : List (F S)) : List (F Two) := R.map (FreeGroup.lift word)

@[simp] theorem length_rels (R : List (F S)) : (rels R).length = R.length :=
  List.length_map _

/-- The two-generator presentation contains the group on the original
alphabet, with the embedding given on letters by `word`. -/
theorem embedding (R : List (F S)) : Emb R (rels R) word := by
  let g (i : ℕ) := ((Encodable.decode (α := S) i).map fun s => proj R (FreeGroup.of s)).getD 1
  obtain ⟨ι, a, b, hi, hg⟩ := realise g
  have hf (s : S) : ev a b (word s) = ι (proj R (FreeGroup.of s)) := by
    simp only [word, map_br, map_cj, ev_x, ev_y, map_pow]
    simpa only [g, Encodable.encodek, Option.map_some, Option.getD_some]
      using hg (Encodable.encode s)
  refine of_realisation ?_ ι hi (ev a b) ?_ hf
  · intro r hr
    exact PresentedGroup.one_of_mem (List.mem_map_of_mem hr)
  · intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    rw [eval_subst ι _ hf, show proj R r = 1 from PresentedGroup.one_of_mem hr, map_one]

end MagicWord.Embedding.TwoGenerators
