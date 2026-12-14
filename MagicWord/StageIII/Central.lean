import MagicWord.StageIII.Construction
import MagicWord.Universal

/-!
# Centrality calculations in Lemmas 6.6 and 6.7

`Cent a q z` says that `z` centralises `J`. The statements are phrased in the
ambient group, so equality of words requires no transport along subgroup coercions.
-/

namespace MagicWord.StageIII
variable {G : Type} [Group G] {a b q e u v w : G}

/-- The centraliser of the first pair. -/
def Cent (a q z : G) := ∀ r, Commute z (value a q r)
theorem Cent.mul (hu : Cent a q u) (hv : Cent a q v) : Cent a q (u * v) :=
  fun r => (hu r).mul_left (hv r)
theorem Cent.inv (hu : Cent a q u) : Cent a q u⁻¹ :=
  fun r => (hu r).inv_left
theorem Cent.pow (hu : Cent a q u) (n : ℕ) : Cent a q (u ^ n) :=
  fun r => (hu r).pow_left n
theorem cent_one (a q : G) : Cent a q 1 := fun _ => Commute.one_left _

namespace Pairs
variable (h : Pairs a b q e)
include h

theorem swap (r : F Two) :
    rot q (rot q (value a q r)) = value a q (theta r) := by
  have hs (s t : G) : rot q (ev s t r) = ev (rot q s) (rot q t) r :=
    map_ev (rot q).toMonoidHom _ _ _
  rw [value, ev_theta, hs, hs, opposite, h.period]

theorem cycle (r : F Two) :
    rot q (rot q (rot q (rot q (value a q r)))) = value a q r := by
  rw [h.swap, h.swap, value, ev_theta, ev_theta]

theorem cent_rot (r : F Two) : Cent a q (rot q (value a q r)) := by
  have h₁ := h.cross
  have h₂ := rotate q h₁
  have h₃ := rotate q h₂
  have h₄ := rotate q h₃
  rw [h.period] at h₄
  have hs : rot q (value a q r) = ev (rot q a) (rot q (opposite a q)) r :=
    map_ev (rot q).toMonoidHom _ _ _
  rw [hs]
  intro s
  exact commute_ev (commute_ev h₁ h₄.symm r).symm (commute_ev h₂.symm h₃ r).symm s

theorem cent_rot_three (r : F Two) :
    Cent a q (rot q (rot q (rot q (value a q r)))) := by
  rw [h.swap]
  exact h.cent_rot _

theorem cent_opposite (hu : Cent a q u) : Cent a q (rot q (rot q u)) := by
  intro r
  have hh := rotate q (rotate q (hu (theta r)))
  rwa [← h.swap, h.cycle] at hh

theorem cent_ap : Cent a q (a ^ p) := fun r =>
  commute_ev (Commute.pow_self a p)
    (commute_rot (commute_rot (Commute.pow_self a p) h.ap) h.ap) r

theorem opposite_pow : opposite a q ^ p = a ^ p := by
  rw [opposite, ← map_pow, ← map_pow, rot_fix.mpr h.ap, rot_fix.mpr h.ap]

theorem cent_ep : Cent a q (e ^ p) := by
  have hq : Commute (e ^ p) q := (rot_fix.mp h.fixed).pow_left p
  exact fun r => commute_ev h.powerA (commute_rot (commute_rot h.powerA hq) hq) r

end Pairs

variable {U W : F Two}

namespace Pairs
variable (h : Pairs a b q (E a q U W))
include h

/-- Cancelling the second factor of the split word, both here and after
rotating twice, compares the two occurrences of `U`. -/
theorem cent_U : Cent a q (value a q (theta U * U⁻¹)) := by
  let u := value a q U
  let t := value a q (U⁻¹ * W)
  have h₂ := congrArg (rot q) h.fixed
  rw [h.fixed] at h₂
  change rot q (u * rot q t) = u * rot q t at h₂
  have he : rot q (rot q (u * rot q t)) = u * rot q t := by rw [h₂, h₂]
  rw [map_mul, map_mul] at he
  have h₁ := (h.cent_rot (U⁻¹ * W) U).symm
  have h₃ := (h.cent_rot_three (U⁻¹ * W) (theta U)).symm
  rw [← h.swap] at h₃
  rw [h₁.eq, h₃.eq] at he
  rw [map_mul, map_inv, ← h.swap]
  have eq : rot q (rot q u) * u⁻¹ = (rot q (rot q (rot q t)))⁻¹ * rot q t := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
    exact he
  rw [eq]
  exact (h.cent_rot_three _).inv.mul (h.cent_rot _)

/-- Formula for the second factor pulled back by one quarter turn. -/
theorem split_back :
    value a q (U⁻¹ * W) = (rot q (rot q (rot q (value a q U))))⁻¹ * E a q U W := by
  have he := h.fixed
  have hx : rot q (value a q (U⁻¹ * W)) = (value a q U)⁻¹ * E a q U W := by
    rw [E, inv_mul_cancel_left]
  have hx' := congrArg (fun z => rot q (rot q (rot q z))) hx
  simpa only [h.cycle, map_mul (rot q), map_inv (rot q), he] using hx'

theorem cent_v : Cent a q (value a q (U⁻¹ ^ 2 * W)) := by
  let u := value a q U
  let t := value a q (U⁻¹ * W)
  have hc := ((h.cent_rot_three U U).inv_left).symm.inv_left
  rw [pow_two, mul_assoc, map_mul, map_inv, h.split_back]
  change Cent a q (u⁻¹ * ((rot q (rot q (rot q u)))⁻¹ * (u * rot q t)))
  rw [← mul_assoc, hc.eq, mul_assoc, inv_mul_cancel_left]
  exact (h.cent_rot_three _).inv.mul (h.cent_rot _)

theorem cent_up : Cent a q (value a q (U ^ p)) := by
  have hc := (h.cent_rot (U⁻¹ * W) U).symm
  have he := h.cent_ep
  rw [E, hc.mul_pow] at he
  have ht := he.mul ((h.cent_rot (U⁻¹ * W)).pow p).inv
  rwa [mul_inv_cancel_right, ← map_pow] at ht

theorem cent_wp : Cent a q (value a q (W ^ p)) := by
  let v := U⁻¹ ^ 2 * W
  have hw : W = U ^ 2 * v := by simp [v, inv_pow]
  have hc := (h.cent_v (U ^ 2)).symm
  rw [hw, map_pow, map_mul, hc.mul_pow, ← map_pow, ← pow_mul,
    Nat.mul_comm, pow_mul, map_pow]
  exact (h.cent_up.pow 2).mul (h.cent_v.pow _)

theorem cent_W : Cent a q (value a q (theta W * W⁻¹)) := by
  let v := U⁻¹ ^ 2 * W
  have hw : W = U ^ 2 * v := by simp [v, inv_pow]
  let z := value a q (theta U * U⁻¹)
  have hz : value a q (theta U) = z * value a q U := by
    simp [z]
  have hc : Commute z (value a q U) := h.cent_U U
  have hv : Cent a q (value a q (theta v)) := by
    rw [← h.swap]
    exact h.cent_opposite h.cent_v
  have hc' : Commute (value a q U ^ 2) (value a q (theta v) * (value a q v)⁻¹) := by
    rw [← map_pow]
    exact ((hv.mul h.cent_v.inv) _).symm
  rw [hw, map_mul, map_mul theta, map_pow theta, map_mul, map_pow, hz, hc.mul_pow,
    map_inv (value a q), map_mul (value a q) (U ^ 2), map_pow (value a q) U, mul_inv_rev,
    mul_assoc, mul_assoc, ← mul_assoc (value a q (theta v)),
    ← mul_assoc (value a q U ^ 2), hc'.eq, mul_inv_cancel_right]
  exact (h.cent_U.pow _).mul (hv.mul h.cent_v.inv)

end Pairs
end MagicWord.StageIII
