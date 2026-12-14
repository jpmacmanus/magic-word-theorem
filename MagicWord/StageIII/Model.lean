import MagicWord.StageIII.Product
import MagicWord.Universal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime

/-! # The commuting pairs inside the central product -/

namespace MagicWord.StageIII
variable {K G : Type} [Group K] [Group G] {U W : F Two}

/-- The part of the model with no infinite cyclic factor. -/
structure Model (U W : F Two) (x₀ x₂ : K) (f : K →* G) (a s : G) : Prop where
  inj : Function.Injective f
  first : a = f x₀
  second : opposite a s = f x₂
  ap : a ^ p = 1
  quartic : s ^ 4 = 1
  da : Commute a (br a s)
  es : Commute (E a s U W) s
  periodD : orderOf (br a s) = p
  periodE : orderOf (E a s U W) = p

private theorem swap_rel {a b : K} (h : Rel2 U W a b) : Rel2 U W b a := by
  refine ⟨h.yp, h.xp, by rw [h.swapW, h.wp], h.swapU.symm, h.swapW.symm, ?_, ?_, ?_, ?_⟩
  · rw [h.swapU]; exact h.uy
  · rw [h.swapU]; exact h.ux
  · rw [h.swapU, h.swapW]; exact h.vy
  · rw [h.swapU, h.swapW]; exact h.vx

def exchange (U W : F Two) : G2 U W →* G2 U W := (swap_rel (rel2_q2 U W)).lift

theorem exchange_q2 (r : F Two) : exchange U W (q2 U W r) = q2 U W (theta r) := by
  rw [exchange, Rel2.lift_q2, theta, map_ev]

theorem exchange_sq (U W : F Two) (g : G2 U W) : exchange U W (exchange U W g) = g := by
  obtain ⟨r,rfl⟩ := q2_surjective U W g
  rw [exchange_q2, exchange_q2, theta, map_ev, map_ev, ev_y, ev_x, ev_self]

namespace Product

variable (θ : K →* K) (hθ : ∀ g, θ (θ g) = g)
variable {i j : K}

theorem comm_word {s : K} (gen : Function.Surjective (ev i j))
    (hi : Commute s i) (hj : Commute s j) (r : K) : Commute s r := by
  obtain ⟨w,rfl⟩ := gen r
  exact commute_ev hi hj w

theorem detect_D (hp : i ^ p = 1) (hi : ¬ ∀ x, Commute i x) :
    orderOf (br (L θ i) (S θ hθ)) = p := by
  haveI : Fact (Nat.Prime p) := ⟨by norm_num [p]⟩
  rw [br_rot, turn_L]
  refine orderOf_eq_prime ?_ ?_
  · rw [((commute θ i i).inv_left).mul_pow, inv_pow, ← map_pow, ← map_pow,
      hp, map_one, map_one, inv_one, mul_one]
  · rw [← map_inv, LR, ne_eq, pair_one]
    exact fun hh => hi fun x => Commute.inv_left_iff.mp (hh.1 x)

theorem detect_E (u w : K) (hc : Commute u w) (hu : ∀ x, Commute (u ^ p) x)
    (ht : θ u = u) (hp : w ^ p = 1) (hw : w ≠ 1) :
    orderOf (L θ u * R θ (u⁻¹ * w)) = p := by
  haveI : Fact (Nat.Prime p) := ⟨by norm_num [p]⟩
  refine orderOf_eq_prime ?_ ?_
  · rw [(commute θ _ _).mul_pow, ← map_pow, ← map_pow, hc.inv_left.mul_pow, hp, mul_one,
      inv_pow, map_inv, identify θ hu (by rw [map_pow, ht]), mul_inv_cancel]
  · rw [LR, ne_eq, pair_one]
    exact fun h => hw (mul_left_cancel (a := u⁻¹) (h.2.2.trans (mul_one _).symm))

theorem fixed_E (u w : K)
    (hz : ∀ x, Commute (u⁻¹ ^ 2 * w) x) (ht : θ u = u) (ht' : θ w = w) :
    Commute (L θ u * R θ (u⁻¹ * w)) (S θ hθ) := by
  let z := u⁻¹ ^ 2 * w
  have hz' : θ z = z := by simp [z, ht, ht']
  have he : u⁻¹ * w = u * z := by simp [z, pow_two, ← mul_assoc]
  rw [← rot_fix, map_mul (rot _), turn_L, turn_R, map_mul θ, map_inv, ht, ht',
    he, map_mul (L θ), map_mul (R θ), ← identify θ hz hz', ← mul_assoc, ← mul_assoc,
    (commute θ _ _).eq]

theorem model (h : Rel2 U W i j) (gen : Function.Surjective (ev i j))
    (ht : θ i = j) (hu : θ (ev i j U) = ev i j U)
    (hw : θ (ev i j W) = ev i j W) (hW : W ∈ commutator _) (hw' : ev i j W ≠ 1) :
    Model U W i j (L θ) (L θ i) (S θ hθ) := by
  have h₂ : opposite (L θ i) (S θ hθ) = L θ j := by rw [opposite, turn_L, turn_R, ht]
  have hE : E (L θ i) (S θ hθ) U W = L θ (ev i j U) * R θ ((ev i j U)⁻¹ * ev i j W) := by
    rw [E, value, h₂, ← map_ev, ← map_ev (L θ), turn_L, map_mul, map_inv]
  have hz := comm_word gen h.vx h.vy
  have hc : Commute (ev i j U) (ev i j W) := by
    have hh := (Commute.self_pow (ev i j U) 2).mul_right (hz (ev i j U)).symm
    rwa [← mul_assoc, inv_pow, mul_inv_cancel, one_mul] at hh
  refine ⟨L_injective θ, rfl, h₂, by rw [← map_pow, h.xp, map_one], S_four θ hθ,
    ?_, ?_, detect_D θ hθ h.xp (fun hi => hw' (ev_derived (hi j) hW)), ?_⟩
  · rw [br_rot, turn_L]
    exact (Commute.refl _).inv_right.mul_right (commute θ _ _)
  · rw [hE]
    exact fixed_E θ hθ _ _ hz hu hw
  · rw [hE]
    exact detect_E θ _ _ hc (comm_word gen h.ux h.uy) hu h.wp hw'

end Product

theorem exists_model (hW : W ∈ commutator _) (hw : orderOf (q2 U W W) = p) :
    ∃ (G : Type) (_ : Group G) (f : G2 U W →* G) (a s : G),
      Model U W (q2 U W x) (q2 U W y) f a s := by
  have h := rel2_q2 U W
  refine ⟨_, _, _, _, _, Product.model (exchange U W) (exchange_sq U W) h ?_ ?_ ?_ ?_ hW ?_⟩
  · rw [ev_self]; exact q2_surjective U W
  · rw [exchange_q2, theta, ev_x]
  · rw [ev_self, exchange, Rel2.lift_q2, h.swapU, ev_self]
  · rw [ev_self, exchange, Rel2.lift_q2, h.swapW, ev_self]
  · rw [ev_self]
    intro h₀
    rw [h₀, orderOf_one] at hw
    exact (by decide : 1 ≠ p) hw

end MagicWord.StageIII
