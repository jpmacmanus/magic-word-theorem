import MagicWord.StageI.Affine
import MagicWord.StageI.Reads
import MagicWord.Universal

/-!
# Lemma 4.10

Only the letters at 0 and p have nonidentity images. We check each factor
of the product separately. This avoids needing disjointness of the orbits
in this direction of the proof.
-/

namespace MagicWord.StageI

local instance : Fact (Nat.Prime 487) := ⟨by norm_num⟩

variable {G : Type} [Group G] {X Y Z : G} {P : F Two} {a h u : I} {b : Bool}

/-- The two surviving letters. -/
def readout (X Y : G) (i : I) : G :=
  if i = 0 then X⁻¹ else if i = 487 then Y⁻¹ else 1

private def letters (X Y : G) (a h : I) (b : Bool) (i : I) : G :=
  signed b (readout X Y (a * i + h))

private theorem read_pair (hp : Reads P X Y Z) (b : Bool) (i j : I) :
    ev (signed b (readout X Y i))⁻¹ (signed b (readout X Y j))⁻¹ P =
      if i = 0 ∧ j = 487 ∧ b = false then Z else 1 := by
  have h0 : (487 : I) ≠ 0 := by decide
  have h1 : (0 : I) ≠ 487 := h0.symm
  have t1 (d : G) := ev_derived (Commute.one_left d) hp.derived
  have t2 (d : G) := ev_derived (Commute.one_right d) hp.derived
  have t3 (d : G) := ev_derived (Commute.refl d) hp.derived
  by_cases hi : i = 0 ∨ i = 487
  · by_cases hj : j = 0 ∨ j = 487
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        cases b <;> simp [signed, readout, h0, h1, t3, hp.xy, hp.yx, hp.inv, hp.rev]
    · push Not at hj
      cases b <;> simp [signed, readout, hj.1, hj.2, t2]
  · push Not at hi
    cases b <;> simp [signed, readout, hi.1, hi.2, t1]

private theorem letter_off (X Y : G) (b : Bool) (i : I)
    (hn : bar a * bar i + bar h ≠ 0) : letters X Y a h b i = 1 := by
  rw [← map_mul, ← map_add] at hn
  have ht : a*i+h ≠ 0 := fun e => hn (e ▸ map_zero bar)
  have hu : a*i+h ≠ 487 := by intro e; rw [e] at hn; exact hn (by decide)
  cases b <;> simp [letters, readout, ht, hu, signed]

private theorem single (X Y : G) (ha : Good a b) (h : I) :
    A (letters X Y a h b) = 1 := by
  unfold A
  by_cases hh : bar h = 0
  · rw [letter_off X Y b 1 (by rw [map_one, mul_one, hh, add_zero]; exact ha.nz)]
    simp [br]
  · rw [letter_off X Y b 0 (by rw [map_zero, mul_zero, zero_add]; exact hh)]
    simp [br]

private theorem double (hp : Reads P X Y Z) (ha : Good a b) (h : I)
    (hu : bar u ≠ 0) :
    atPair (letters X Y a h b) P u =
      if ((a*u+h = 0 ∧ a*(488*u)+h = 487) ∨
          (a*(-u)+h = 0 ∧ a*(-(488*u))+h = 487)) ∧ b = false then Z else 1 := by
  have hs : bar (488*u) = bar u := by rw [map_mul, show bar 488 = 1 by decide, one_mul]
  have ne := mul_ne_zero ha.nz hu
  have hf : bar a * bar u ≠ -(bar a * bar u) := by
    intro e
    have eq : 2 * (bar a * bar u) = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e
    exact (mul_ne_zero (by decide) ne) eq
  have ht : a*u+h = 0 → bar a * bar u + bar h = 0 := by
    intro e; rw [← map_mul, ← map_add, e, map_zero]
  have ht' : a*(-u)+h = 0 → -(bar a * bar u) + bar h = 0 := by
    intro e; rw [← mul_neg, ← map_neg, ← map_mul, ← map_add, e, map_zero]
  unfold atPair N
  by_cases pos : bar a * bar u + bar h = 0
  · have neg : -(bar a * bar u) + bar h ≠ 0 := fun e => hf (add_right_cancel (pos.trans e.symm))
    have hh : bar h ≠ 0 := by intro e; rw [e, add_zero] at pos; contradiction
    rw [letter_off X Y b 0 (by rw [map_zero, mul_zero, zero_add]; exact hh),
      letter_off X Y b (-u) (by rw [map_neg, mul_neg]; exact neg),
      letter_off X Y b (-(488*u)) (by rw [map_neg, hs, mul_neg]; exact neg)]
    simp only [inv_one, mul_one, letters, read_pair hp, show a*(-u)+h ≠ 0 from fun e => neg (ht' e),
      false_and, or_false, and_assoc]
  have npos : a*u+h ≠ 0 := fun e => pos (ht e)
  rw [letter_off X Y b u pos, letter_off X Y b (488*u) (by rw [hs]; exact pos)]
  by_cases neg : -(bar a * bar u) + bar h = 0
  · have hh : bar h ≠ 0 := by intro e; rw [e, add_zero, neg_eq_zero] at neg; contradiction
    rw [letter_off X Y b 0 (by rw [map_zero, mul_zero, zero_add]; exact hh)]
    simp only [inv_one, one_mul, letters, read_pair hp, npos, false_and, false_or, and_assoc]
  rw [letter_off X Y b (-u) (by rw [map_neg, mul_neg]; exact neg),
      letter_off X Y b (-(488*u)) (by rw [map_neg, hs, mul_neg]; exact neg)]
  simp only [inv_one, one_mul, mul_one, npos, show a*(-u)+h ≠ 0 from fun e => neg (ht' e),
    false_and, false_or, if_false]
  exact ev_derived (Commute.refl _) hp.derived


private theorem mul_p (a : I) : 487 * a = 487 ↔ bar a = 1 := by
  rw [← ZMod.natCast_zmod_val a, map_natCast]
  have he (n : ℕ) : 487 * (n : I) = 487 ↔ (n : ZMod 487) = 1 := by
    rw [show (487 : I) = (↑(487 : ℕ) : I) by rfl, ← Nat.cast_mul,
      ZMod.natCast_eq_natCast_iff, ← Nat.cast_one (R := ZMod 487),
      ZMod.natCast_eq_natCast_iff]
    constructor
    · intro h
      exact Nat.ModEq.mul_left_cancel' (c := 487) (by decide) (by rw [mul_one]; exact h)
    · intro h
      simpa only [mul_one] using h.mul_left' 487
  exact he _

private theorem aligned (a h : I) :
    (a+h = 0 ∧ a*488+h = 487) ↔ (bar a = 1 ∧ h = -a) := by
  rw [add_eq_zero_iff_neg_eq, eq_comm (a := -a)]
  by_cases he : h = -a
  · rw [he, show a*488+ -a = 487*a by ring, mul_p]
    simp
  · simp [he]

private theorem hit (ha : Good a b) (h : I) :
    (((a*1+h = 0 ∧ a*(488*1)+h = 487) ∨
      (a*(-1)+h = 0 ∧ a*(-(488*1))+h = 487)) ∧ b = false) ↔
    (bar a = 1 ∧ h = -a) := by
  simp only [mul_one, mul_neg, ← neg_mul, aligned, map_neg, neg_neg]
  constructor
  · rintro ⟨hh, hb⟩
    rcases hh with h1 | ⟨h1, _⟩
    · exact h1
    · have h2 : bar a = -1 := by rw [← h1, neg_neg]
      exact Bool.noConfusion (hb.symm.trans (ha.at_neg h2))
  · intro h1
    exact ⟨.inl h1, ha.at_one h1.1⟩

variable {R : List (F Two)} {W : F Two}

private theorem positive (ht : ∀ P ∈ tests R, Reads P X Y 1) (hs : Reads (star W) X Y Z)
    (ha : Good a b) (h : I) :
    Dplus R W (letters X Y a h b) = if bar a = 1 ∧ h = -a then Z else 1 := by
  rw [Dplus, List.prod_eq_one, one_mul, double hs ha h (by rw [map_one]; exact one_ne_zero)]
  · simp only [hit ha h]
  intro r hr
  obtain ⟨⟨P,j⟩, hj, rfl⟩ := List.mem_map.mp hr
  have hp : P ∈ tests R := by
    rw [show P = _ from List.fst_eq_of_mem_zipIdx hj]
    apply List.getElem_mem
  have aux (k : ℕ) : atPair (letters X Y a h b) P (g ^ k) = 1 := by
    have hn : Good (g ^ k) false := ⟨k, rfl⟩
    rw [double (ht P hp) ha h hn.nz, ite_self]
  simp only [orbit, omega_def, ← pow_add, aux, one_mul]

theorem readout_eval (ht : ∀ P ∈ tests R, Reads P X Y 1) (hs : Reads (star W) X Y Z)
    (a h : I) (b : Bool) (ha : Good a b) :
    FreeGroup.lift (readout X Y) (aff a h b (W1 R W)) =
      (if bar a = 1 ∧ h = -a then Z else 1) * (if bar a = -1 ∧ h = a then Z else 1)⁻¹ := by
  have hcomp : (FreeGroup.lift (readout X Y)).comp (aff a h b) =
      FreeGroup.lift (letters X Y a h b) := by
    ext i
    cases b <;> simp [letters, aff, signed]
  have hi : iota (letters X Y a h b) = letters X Y (-a) h (!b) := by
    funext i
    cases b <;> simp [iota, letters, signed]
  have hg : Good (-a) (!b) := by
    have hm := ha.mul (show Good (-1) true from ⟨0, by simp [signedMul]⟩)
    cases b <;> simpa using hm
  rw [← MonoidHom.comp_apply, hcomp, lift_W1, single X Y ha h, one_mul, D,
    positive ht hs ha h, hi, positive ht hs hg h, map_neg, neg_neg]
  simp only [neg_eq_iff_eq_neg]

end MagicWord.StageI
