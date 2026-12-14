import MagicWord.Clever
import MagicWord.StageII.Realisation

/-! # The Uncanny Word Theorem (5.2) -/

namespace MagicWord

variable {S : Type} [Encodable S]

open StageII in
theorem uncanny_compressed (R : List (F S)) (W : F S) :
    uncanny R W ∈ commutator (F Two) ∧
    (proj R W = 1 → q2 U (uncanny R W) (uncanny R W) = 1) ∧
    (proj R W ≠ 1 → CentralCover (FP (Embedding.compress R)) (G2 U (uncanny R W)) ∧
      orderOf (q2 U (uncanny R W) (uncanny R W)) = p) := by
  obtain ⟨_,h₀,h₁⟩ := clever_compressed R W
  unfold uncanny
  refine ⟨Phi_mem _, fun h => ?_, fun h => ?_⟩
  · rw [← induced_q, h₀ h, map_one]
  · obtain ⟨hc, ho⟩ := h₁ h
    have hi := induced_injective _ ho
    refine ⟨hc.map _ hi, ?_⟩
    rw [← induced_q, orderOf_injective _ hi, ho]

open StageII in
/-- Theorem 5.2. -/
theorem uncannyWordTheorem (R : List (F S)) (W : F S) :
    uncanny R W ∈ commutator (F Two) ∧
    (proj R W = 1 → q2 U (uncanny R W) (uncanny R W) = 1) ∧
    (proj R W ≠ 1 → CentralCover (FP R) (G2 U (uncanny R W)) ∧
      orderOf (q2 U (uncanny R W) (uncanny R W)) = p) := by
  obtain ⟨hd,h₀,h₁⟩ := uncanny_compressed R W
  exact ⟨hd, h₀, fun h => ⟨restrict_input R (h₁ h).1, (h₁ h).2⟩⟩

end MagicWord
