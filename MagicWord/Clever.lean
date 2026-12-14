import MagicWord.Construction
import MagicWord.StageI.Forcing
import MagicWord.StageI.Realisation
import MagicWord.Covers

/-! # The Clever Word Theorem (4.2) -/

namespace MagicWord

variable {S : Type} [Encodable S]

namespace StageI

/-- Theorem 4.2 on inputs satisfying the bound of §4.1. -/
theorem bounded (R : List (F Two)) (W : F Two) (hr : R.length ≤ 26) :
    W1 R W ∈ commutator (F I) ∧
    (proj R W = 1 → q1 (W1 R W) (W1 R W) = 1) ∧
    (proj R W ≠ 1 → CentralCover (FP R) (G1 (W1 R W)) ∧
      orderOf (q1 (W1 R W) (W1 R W)) = p) :=
  ⟨W1_mem R W, (canonical R W).vanishes hr, fun hw => realise hw ((canonical R W).forced hr)⟩

end StageI

/-- Retain the cover of the intermediate presentation for the final
passage to the derived subgroup in §6. -/
theorem clever_compressed (R : List (F S)) (W : F S) :
    clever R W ∈ commutator (F I) ∧
    (proj R W = 1 → q1 (clever R W) (clever R W) = 1) ∧
    (proj R W ≠ 1 → CentralCover (FP (Embedding.compress R)) (G1 (clever R W)) ∧
      orderOf (q1 (clever R W) (clever R W)) = p) := by
  obtain ⟨hd, h₀, h₁⟩ := StageI.bounded (Embedding.compress R) (FreeGroup.lift Embedding.encode W)
    (by rw [Embedding.length_compress]; decide)
  have he := (Embedding.embedding R).reflects W
  exact ⟨hd, fun h => h₀ (he.mpr h), fun h => h₁ (he.not.mpr h)⟩

theorem restrict_input {H : Type} [Group H] (R : List (F S))
    (h : CentralCover (FP (Embedding.compress R)) H) : CentralCover (FP R) H := by
  obtain ⟨L, π, hπ, hc⟩ := h
  have le : (Embedding.inclusion R).range ≤ π.range := by
    rw [MonoidHom.range_eq_top.mpr hπ]; exact le_top
  exact (CentralCover.restrict π hc _ (Embedding.inclusion_injective R) le).map _
    L.subtype_injective

/-- Theorem 4.2. -/
theorem cleverWordTheorem (R : List (F S)) (W : F S) :
    clever R W ∈ commutator (F I) ∧
    (proj R W = 1 → q1 (clever R W) (clever R W) = 1) ∧
    (proj R W ≠ 1 → CentralCover (FP R) (G1 (clever R W)) ∧
      orderOf (q1 (clever R W) (clever R W)) = p) := by
  obtain ⟨hd, h₀, h₁⟩ := clever_compressed R W
  exact ⟨hd, h₀, fun h => ⟨restrict_input R (h₁ h).1, (h₁ h).2⟩⟩

end MagicWord
