import MagicWord.StageIII.Stable
import MagicWord.StageIII.Vanish
import MagicWord.CoverMaps

/-!
# Proposition 6.4(2)

Adjoin an infinite cyclic coordinate to make the two powers conjugate in
an HNN extension.  The first coordinate detects exactly the required
relations on the first pair. The extra central factor detects the order.
-/

namespace MagicWord.StageIII
variable {G H : Type} [Group G] [Group H] {U W : F Two}

theorem map_value (f : G →* H) (a q : G) (r : F Two) :
    f (value a q r) = value (f a) (f q) r := by
  rw [value, map_ev, opposite, map_rot, map_rot]
  rfl

theorem order_inl (a : G) : orderOf (a, (1 : Z)) = orderOf a :=
  orderOf_injective (MonoidHom.inl G Z) (fun _ _ h => congrArg Prod.fst h) a

theorem E_prod (a s : G) (u v : Z) (hU : U ∈ commutator _) (hW : W ∈ commutator _) :
    E (a,u) (s,v) U W = (E a s U W, (1 : Z)) := by
  refine Prod.ext (map_E (MonoidHom.fst G Z) _ _ _ _) ?_
  change MonoidHom.snd G Z (E (a,u) (s,v) U W) = 1
  rw [map_E]
  change E u v U W = 1
  rw [E, value, map_mul (ev u (opposite u v)), map_inv (ev u (opposite u v)),
    ev_derived (Commute.all _ _) hU, ev_derived (Commute.all _ _) hW]
  simp

theorem br_prod (a s : G) (u v : Z) : br (a,u) (s,v) = (br a s, (1 : Z)) :=
  Prod.ext rfl ((br_eq_one u v).mpr (Commute.all u v))

def height (neg : Bool) : Z := Multiplicative.ofAdd (if neg then -4 else 4)

theorem signed_quartic (neg : Bool) (a s : G) (ha : a ^ p = 1) (hs : s ^ 4 = 1) :
    (s, (Multiplicative.ofAdd p : Z)) ^ 4 = signed neg ((a, height neg) ^ p) := by
  rw [Prod.pow_mk, Prod.pow_mk, ha, hs]
  cases neg
  · exact Prod.ext rfl (by change (Multiplicative.ofAdd (p : ℤ)) ^ 4 = height false ^ p; decide)
  · exact Prod.ext inv_one.symm (by
      change (Multiplicative.ofAdd (p : ℤ)) ^ 4 = (height true ^ p)⁻¹; decide)

theorem signed_map (f : G →* H) (neg : Bool) (a : G) :
    f (signed neg a) = signed neg (f a) := by cases neg <;> simp [signed]

theorem bs_model {neg : Bool} {A S : G} {b : H} {j : G →* H}
    (h : S ^ 4 = signed neg (A ^ p)) (ht : rot b (j (A ^ 122)) = j S) :
    cj (j A ^ (p + 1)) b = signed neg (j A ^ p) := by
  rw [show cj (j A ^ (p + 1)) b = rot b (j A ^ (122 * 4 : ℕ)) from (rot_apply _ _).symm]
  rw [pow_mul, ← map_pow, map_pow, ht, ← map_pow, h, signed_map, map_pow]

theorem detect_model {A S : G} {b ζ : H} {j : G →* H}
    (ht : rot b (j (A ^ 122)) = j S) (hd : rot b (j (br A S)) = j (E A S U W) * ζ)
    (hc : Commute ζ (j (E A S U W))) : ev (j A) b (magic U W) = ζ := by
  rw [magic_eval, ← map_pow j, ht, ← map_br, ← map_E, hd, hc.symm.eq, mul_inv_cancel_right]

set_option maxRecDepth 4000 in
/-- Realise the relations while retaining a projection on the first pair. -/
theorem realise_model (neg : Bool) (hU : U ∈ commutator _) (hW : W ∈ commutator _)
    (hw : orderOf (q2 U W W) = p) :
    ∃ (T : Type) (_ : Group T) (a b : T), Rel3 neg (magic U W) a b ∧
      (∀ r, value a (rot b (a ^ 122)) r = 1 → q2 U W r = 1) ∧
      ∀ n : ℕ, ev a b (magic U W) ^ n = 1 → p ∣ n := by
  obtain ⟨G,gg,f,a,s,m⟩ := exists_model hW hw
  let A := (a, height neg)
  let S := (s, (Multiplicative.ofAdd p : Z))
  let D := br A S
  let B := E A S U W
  have hd : D = (br a s, (1 : Z)) := br_prod _ _ _ _
  have he : B = (E a s U W, (1 : Z)) := E_prod _ _ _ _ hU hW
  have ho : orderOf D = p := by rw [hd, order_inl, m.periodD]
  have ho' : orderOf B = p := by rw [he, order_inl, m.periodE]
  have had : Commute (A ^ 122) D := by
    rw [hd]
    exact (show Commute A (br a s,(1 : Z)) from Prod.ext m.da.eq
      (Commute.one_right (height neg)).eq).pow_left 122
  have hse : Commute S B := by
    rw [he]
    exact Prod.ext m.es.symm.eq (Commute.one_right (Multiplicative.ofAdd (p : ℤ))).eq
  have ha : (A ^ 122).2.toAdd ≠ 0 := by
    unfold A
    rw [Prod.pow_mk]
    change (height neg ^ 122).toAdd ≠ 0
    cases neg <;> decide
  have hs : S.2.toAdd ≠ 0 := by change (p : ℤ) ≠ 0; decide
  obtain ⟨T,gt,j,b,ζ,hj,ht,hδ,hζ,hc,hp⟩ :=
    align_triples _ _ _ _ had hse ha hs (by rw [hd]) (by rw [he]) (ho.trans ho'.symm)
  have hmagic : ev (j A) b (magic U W) = ζ :=
    detect_model (U := U) (W := W) (A := A) (S := S) (j := j) ht hδ hc
  refine ⟨T,gt,j A,b,⟨bs_model (signed_quartic neg a s m.ap m.quartic) ht,
    by rw [hmagic, ← rot_fix]; exact hζ⟩, ?_, ?_⟩
  · intro r hr
    rw [← map_pow j, ht, ← map_value, ← map_one j] at hr
    have hh := congrArg (MonoidHom.fst G Z) (hj hr)
    rw [map_value, map_one] at hh
    change value a s r = 1 at hh
    rw [value, m.second, m.first, ← map_ev, ev_self, ← map_one f] at hh
    exact m.inj hh
  · intro n hn
    rw [hmagic] at hn
    rw [← ho]
    exact hp n hn

/-- Proposition 6.4(2). The divisibility formulation includes infinite order. -/
theorem realise (neg : Bool) (hU : U ∈ commutator _) (hW : W ∈ commutator _)
    (hw : orderOf (q2 U W W) = p) :
    CentralCover (G2 U W) (G3 neg (magic U W)) ∧
    ∀ n : ℕ, q3 neg (magic U W) (magic U W) ^ n = 1 → p ∣ n := by
  obtain ⟨T,gt,a,b,h,hk,hp⟩ := realise_model neg hU hW hw
  let π := q3 neg (magic U W)
  let q := rot (π y) (π x ^ 122)
  refine ⟨cover_of_maps (value (π x) q) (q2 U W) (q2_surjective U W) ?_ ?_, ?_⟩
  · intro r hr
    have hh := congrArg h.lift hr
    unfold q π at hh
    rw [map_value, map_rot, map_pow, Rel3.lift_q3, Rel3.lift_q3, ev_x, ev_y, map_one] at hh
    exact hk r hh
  · intro r hr
    exact (pairs_magic (rel3_q3 neg (magic U W))).central_killed hW hr
  · intro n hn
    have hh := congrArg h.lift hn
    rw [map_pow, Rel3.lift_q3, map_one] at hh
    exact hp n hh

end MagicWord.StageIII
