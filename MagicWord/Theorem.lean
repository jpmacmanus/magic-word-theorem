import MagicWord.Uncanny
import MagicWord.StageIII.Realise

/-!
# The Magic Word Theorem (6.2)

The numbered alphabet of a finite presentation may always be taken to be
`Fin n`. The proof works for any encodable alphabet. The input relators
are a list and the same free word is used in both signed presentations.
-/

namespace MagicWord

variable {S : Type} [Encodable S]

/-- The order calculation actually gives divisibility of every exponent
annihilating the marked element. This includes the infinite-order case. -/
theorem magicWordDivisibility (R : List (F S)) (W : F S) :
    magicWord R W ∈ commutator (F Two) ∧
    ∀ neg : Bool, let u := q3 neg (magicWord R W) (magicWord R W)
                  (proj R W = 1 → u = 1) ∧
                  (proj R W ≠ 1 → CentralCover (FP R) (G3 neg (magicWord R W)) ∧
                    ∀ n : ℕ, u ^ n = 1 → p ∣ n) := by
  obtain ⟨hd,h₀,h₁⟩ := uncanny_compressed R W
  refine ⟨StageIII.magic_mem StageII.U_mem hd, fun neg =>
    ⟨fun hw => StageIII.vanish neg StageII.U_mem hd (h₀ hw), fun hw => ?_⟩⟩
  obtain ⟨hc,ho⟩ := h₁ hw
  obtain ⟨hj,hn⟩ := StageIII.realise neg StageII.U_mem hd ho
  -- The substitution of §4.1 already embeds the input in the derived
  -- subgroup. Apply the last paragraph of §6 to this embedding.
  exact ⟨hc.twice hj (Embedding.inclusion R) (Embedding.inclusion_injective R)
    (Embedding.inclusion_le R), hn⟩

/-- **The Magic Word Theorem, Theorem 6.2.**
The output of the explicit construction belongs to the derived subgroup.
For each sign it vanishes on trivial input. Otherwise the parser contains
a central extension of the input group, and no positive power below 487
kills the marked element. -/
theorem magicWordTheorem (R : List (F S)) (W : F S) :
    magicWord R W ∈ commutator (F Two) ∧
    ∀ neg : Bool, let u := q3 neg (magicWord R W) (magicWord R W)
                  (proj R W = 1 → u = 1) ∧
                  (proj R W ≠ 1 → CentralCover (FP R) (G3 neg (magicWord R W)) ∧
                    ∀ n : ℕ, 0 < n → n < 487 → u ^ n ≠ 1) := by
  obtain ⟨hd,hs⟩ := magicWordDivisibility R W
  refine ⟨hd, fun neg => ⟨(hs neg).1, fun hw => ?_⟩⟩
  obtain ⟨hc,hn⟩ := (hs neg).2 hw
  exact ⟨hc, fun n hpos hlt h => hlt.not_ge (Nat.le_of_dvd hpos (hn n h))⟩

end MagicWord
