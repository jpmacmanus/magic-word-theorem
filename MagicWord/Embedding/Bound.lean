import MagicWord.Embedding.Compression

/-!
# The embedding as a homomorphism of presented groups

The theorem in §4.1 requires at most 26 relators. The main construction
uses 17. An optional list of length exactly 26 is supplied at the end.
-/

namespace MagicWord

variable {S T : Type}

namespace Emb

variable {R : List (F S)} {Q : List (F T)} {f : S → F T}

/-- Descend a substitution which preserves and reflects triviality. -/
def hom (h : Emb R Q f) : FP R →* FP Q :=
  QuotientGroup.lift (Subgroup.normalClosure {w | w ∈ R})
    ((proj Q).comp (FreeGroup.lift f)) (by
      intro w hw
      exact MonoidHom.mem_ker.mpr ((h.reflects w).mpr (PresentedGroup.mk_eq_one_iff.mpr hw)))

@[simp] theorem hom_proj (h : Emb R Q f) (w : F S) :
    h.hom (proj R w) = proj Q (FreeGroup.lift f w) := rfl

theorem hom_injective (h : Emb R Q f) : Function.Injective h.hom := by
  apply (injective_iff_map_eq_one h.hom).mpr
  intro a
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ a
  exact (h.reflects w).mp

theorem hom_le (h : Emb R Q f) (hf : ∀ s, f s ∈ commutator (F T)) :
    h.hom.range ≤ commutator (FP Q) := by
  have hmap : (commutator (F T)).map (proj Q) ≤ commutator (FP Q) := by
    rw [map_commutator_eq, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  rintro _ ⟨a, rfl⟩
  change a ∈ (commutator (FP Q)).comap h.hom
  refine PresentedGroup.generated_by _ _ ?_ a
  intro s
  change h.hom (proj R (FreeGroup.of s)) ∈ commutator (FP Q)
  rw [hom_proj, FreeGroup.lift_apply_of]
  exact hmap (Subgroup.mem_map_of_mem (proj Q) (hf s))

end Emb

namespace Embedding

variable [Encodable S]

/-- The actual embedding into the two-generator seventeen-relator group. -/
def inclusion (R : List (F S)) : FP R →* FP (compress R) := (embedding R).hom

@[simp] theorem inclusion_proj (R : List (F S)) (w : F S) :
    inclusion R (proj R w) = proj (compress R) (FreeGroup.lift encode w) := rfl

theorem inclusion_injective (R : List (F S)) : Function.Injective (inclusion R) :=
  (embedding R).hom_injective

theorem inclusion_le (R : List (F S)) :
    (inclusion R).range ≤ commutator (FP (compress R)) :=
  (embedding R).hom_le encode_mem

/-- Optional fixed-length format, with nine redundant empty relators. -/
def padded (R : List (F S)) : List (F Two) := compress R ++ List.replicate 9 1

@[simp] theorem length_padded (R : List (F S)) : (padded R).length = 26 := by
  rw [padded, List.length_append, length_compress, List.length_replicate]

theorem padded_embedding (R : List (F S)) : Emb R (padded R) encode where
  reflects w := by
    rw [← (embedding R).reflects]
    constructor
    · apply TwoGenerators.kills
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact PresentedGroup.one_of_mem h
      · rw [(List.mem_replicate.mp h).2, map_one]
    · apply TwoGenerators.kills
      intro r hr
      exact PresentedGroup.one_of_mem (List.mem_append_left _ hr)

end Embedding
end MagicWord
