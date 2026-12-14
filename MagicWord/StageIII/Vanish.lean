import MagicWord.StageIII.Transfer

/-! # Proposition 6.4(1) and the kernel containment in Proposition 6.4(2) -/

namespace MagicWord.StageIII
variable {G : Type} [Group G] {a b q e d : G} {r s U W : F Two}

/-- Evaluation on the diagonal records the total exponent sum. The values
of both power relators there are the same as their values in `J`. -/
def diff (a q : G) (r : F Two) : G := value a q r * (ev a a r)⁻¹

@[mk_iff invariant_iff] structure Invariant (a q d : G) (r : F Two) : Prop where
  cent : Cent a q (value a q r)
  diag : Cent a q (ev a a r)
  norm : Commute (transfer q (diff a q r)) d

namespace Invariant
theorem good (h : Invariant a q d r) : Good a q (diff a q r) := by
  refine ⟨h.cent.mul h.diag.inv, r * (ev x x r)⁻¹, ?_⟩
  simp only [diff, value, map_mul, map_inv, map_ev, ev_x]

theorem mul (h : Pairs a b q e) (hr : Invariant a q d r) (hs : Invariant a q d s) :
    Invariant a q d (r * s) := by
  have hh : Commute (value a q s) (ev a a r)⁻¹ :=
    (hr.diag s).symm.inv_right
  have hk : Commute (ev a a s)⁻¹ (ev a a r)⁻¹ :=
    (commute_ev (commute_ev (Commute.refl a) (Commute.refl a) s).symm
      (commute_ev (Commute.refl a) (Commute.refl a) s).symm r).inv_inv
  have hd : diff a q (r * s) = diff a q r * diff a q s := by
    simp only [diff, map_mul, mul_inv_rev]
    rw [hk.eq, hh.mul_mul_mul_comm]
  refine ⟨by rw [map_mul]; exact hr.cent.mul hs.cent,
    by rw [map_mul]; exact hr.diag.mul hs.diag, ?_⟩
  rw [hd, h.transfer_mul hr.good hs.good]
  exact hr.norm.mul_left hs.norm

theorem inv (h : Pairs a b q e) (hr : Invariant a q d r) :
    Invariant a q d r⁻¹ := by
  have hd : diff a q r⁻¹ = (diff a q r)⁻¹ := by
    simp only [diff, map_inv, mul_inv_rev, inv_inv]
    exact (hr.diag r).inv_right.symm.eq
  refine ⟨by rw [map_inv]; exact hr.cent.inv,
    by rw [map_inv]; exact hr.diag.inv, ?_⟩
  rw [hd, h.transfer_inv hr.good]
  exact hr.norm.inv_left

theorem conj (hr : Invariant a q d r) (s : F Two) :
    Invariant a q d (s * r * s⁻¹) := by
  have hc : Commute (ev a a r) (ev a a s) :=
    commute_ev (commute_ev (Commute.refl a) (Commute.refl a) r).symm
      (commute_ev (Commute.refl a) (Commute.refl a) r).symm s
  simpa only [invariant_iff, diff, map_mul, map_inv, (hr.cent s).symm.eq,
    hc.symm.eq, mul_inv_cancel_right] using hr

theorem equal (hc : Cent a q (value a q r)) (he : ev a a r = value a q r) :
    Invariant a q d r := by
  refine ⟨hc, he.symm ▸ hc, ?_⟩
  rw [diff, he, mul_inv_cancel, transfer_one]
  exact Commute.one_left _

theorem relators (h : Pairs a b q e) {R : Set (F Two)}
    (hr : ∀ r ∈ R, Invariant a q d r) (hs : s ∈ Subgroup.normalClosure R) :
    Invariant a q d s := by
  let K : Subgroup (F Two) :=
    { carrier := {r | Invariant a q d r}
      one_mem' := equal (by rw [map_one]; exact cent_one _ _) (by simp)
      mul_mem' := fun hx hy => mul h hx hy
      inv_mem' := fun hx => inv h hx }
  haveI : K.Normal := ⟨fun _ hx y => conj hx y⟩
  have hK : Subgroup.normalClosure R ≤ K := Subgroup.normalClosure_le_normal (fun r => hr r)
  exact hK hs

end Invariant

namespace Pairs
variable (h : Pairs a b q (E a q U W))
include h

theorem invariant_theta (hc : Cent a q (value a q (theta r * r⁻¹))) :
    Invariant a q d (theta r * r⁻¹) := by
  have hh : ev a a (theta r * r⁻¹) = 1 := by rw [map_mul, map_inv, ev_theta, mul_inv_cancel]
  refine ⟨hc, by rw [hh]; exact cent_one _ _, ?_⟩
  rw [diff, hh, inv_one, mul_one, h.transfer_theta]
  exact Commute.one_left _

omit h in
theorem invariant_br (hc : Cent a q (value a q r)) (s : F Two) :
    Invariant a q d (br r s) := by
  have hh : value a q (br r s) = 1 := by rw [map_br, br_eq_one]; exact hc s
  refine Invariant.equal (by rw [hh]; exact cent_one _ _) ?_
  rw [hh, map_br, br_eq_one]
  exact commute_ev (commute_ev (Commute.refl a) (Commute.refl a) r).symm
    (commute_ev (Commute.refl a) (Commute.refl a) r).symm s

/-- Lemma 6.7. The parameter `d` allows a first application with `d = 1`
to deduce centrality alone, followed by the application with `d = b`. -/
theorem invariant_killed (hW : W ∈ commutator _)
    (hd : Commute (transfer q (value a q (W ^ p))) d)
    (hr : q2 U W r = 1) : Invariant a q d r := by
  have hc : r ∈ Subgroup.normalClosure {t | t ∈ rels2 U W} :=
    PresentedGroup.mk_eq_one_iff.mp hr
  refine Invariant.relators h ?_ hc
  change ∀ t ∈ rels2 U W, Invariant a q d t
  simp only [rels2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, h.invariant_theta h.cent_U, h.invariant_theta h.cent_W,
    invariant_br h.cent_up x, invariant_br h.cent_up y,
    invariant_br h.cent_v x, invariant_br h.cent_v y⟩
  · exact Invariant.equal (by rw [value, map_pow, ev_x]; exact h.cent_ap)
      (by rw [value, map_pow, map_pow, ev_x, ev_x])
  · exact Invariant.equal (by rw [value, map_pow, ev_y, h.opposite_pow]; exact h.cent_ap)
      (by rw [value, map_pow, map_pow, ev_y, ev_y, h.opposite_pow])
  · have hz : ev a a (W ^ p) = 1 := by rw [map_pow, ev_derived (Commute.refl a) hW, one_pow]
    exact ⟨h.cent_wp, by rw [hz]; exact cent_one _ _,
      by rw [diff, hz, inv_one, mul_one]; exact hd⟩

theorem central_killed (hW : W ∈ commutator _) (hr : q2 U W r = 1) :
    Cent a q (value a q r) := (h.invariant_killed hW (Commute.one_right _) hr).cent

theorem E_commutes (hW : W ∈ commutator _) (hw : q2 U W W = 1) :
    Commute (E a q U W) b := by
  have hg : Good a q (value a q W) := ⟨h.central_killed hW hw, W, rfl⟩
  have hp : Commute (transfer q (value a q (W ^ p))) b := by
    rw [map_pow, h.transfer_pow hg, h.transfer_word, ← pow_mul, pow_mul']
    exact h.powerB.pow_left 4
  have hh := (h.invariant_killed hW hp hw).norm
  rw [diff, ev_derived (Commute.refl a) hW, inv_one, mul_one, h.transfer_word] at hh
  exact (commute_from_powers (m := 4) (n := p) (by decide) hh.symm h.powerB.symm).symm

end Pairs

theorem vanish_model {neg : Bool} (h : Rel3 neg (magic U W) a b)
    (hU : U ∈ commutator _) (hW : W ∈ commutator _) (hw : q2 U W W = 1) :
    ev a b (magic U W) = 1 := by
  have hp := pairs_magic h
  have hc := hp.collapse (hp.E_commutes hW hw)
  rw [magic_eval, br_rot, hc, inv_mul_cancel, map_one, E, value, opposite, hc, hc,
    map_mul, map_inv, ev_derived (Commute.refl a) hU, ev_derived (Commute.refl a) hW]
  simp

/-- Proposition 6.4(1). -/
theorem vanish (neg : Bool) (hU : U ∈ commutator _) (hW : W ∈ commutator _)
    (hw : q2 U W W = 1) : q3 neg (magic U W) (magic U W) = 1 := by
  simpa only [ev_self] using vanish_model (rel3_q3 neg (magic U W)) hU hW hw

end MagicWord.StageIII
