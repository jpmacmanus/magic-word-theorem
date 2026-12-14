import MagicWord.StageII.Symmetries
import MagicWord.Universal

/-!
# Descending the substitution (Lemma 5.4, first assertion)

In the induction over Gamma, the reflected case evaluates the induction hypothesis
at the interchanged arguments. This avoids any appeal to an implicit action of
automorphisms on a quotient.
-/

namespace MagicWord.StageII
variable {G : Type} [Group G]

private lemma commute_eval {a b z : G} (ha : Commute z a) (hb : Commute z b) (V : F Two) :
    Commute z (ev a b V) := by
  induction V using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Commute.one_right _
  | of i =>
    cases i
    · rw [show FreeGroup.of false = x by rfl, ev_x]; exact ha
    · rw [show FreeGroup.of true = y by rfl, ev_y]; exact hb
  | inv_of i h => rw [map_inv]; exact h.inv_right
  | mul a b h k => rw [map_mul]; exact h.mul_right k

private lemma swap {a b : G} {W : F Two} (h : Rel2 U W a b) : Rel2 U W b a := by
  refine ⟨h.yp, h.xp, ?_, h.swapU.symm, h.swapW.symm, ?_, ?_, ?_, ?_⟩
  · rw [h.swapW]; exact h.wp
  · rw [h.swapU]; exact h.uy
  · rw [h.swapU]; exact h.ux
  · rw [h.swapU, h.swapW]; exact h.vy
  · rw [h.swapU, h.swapW]; exact h.vx

private structure Actions (a b w : G) : Prop where
  same : S b a = S a b
  torsion : D₀ a b ^ (p ^ 2) = 1
  shift : Commute w (D₀ a b)
  scale : Commute w (S a b)
  letter : ∀ i, Commute w (StageII.letter a b i)

private theorem actions {a b : G} {W : F I} (h : Rel2 U (Phi W) a b) :
    Actions (P a b) (P b a) (ev a b (Phi W)) := by
  have hu := commute_eval h.ux h.uy
  have hv := commute_eval h.vx h.vy
  have hs : S (P b a) (P a b) = S (P a b) (P b a) := by
    symm
    apply alt_eq (S (P a b) (P b a)) (S (P b a) (P a b))
    · exact (eval_U b a).symm.trans (h.swapU.trans (eval_U a b))
    · have hh := hu (S (P x y) (P y x))
      rw [eval_U, map_S, map_P, map_P, ev_x, ev_y] at hh
      exact hh
  have he : ev a b U = S (P a b) (P b a) ^ period := by rw [eval_U, hs, alt_self]
  have ht := D_order _ _ hs (by
    rw [← he]
    simpa only [D, map_br, map_P, ev_x, ev_y] using hu (D (P x y) (P y x)))
  have hd := commute_period (D₀_sq _ _ hs) ht
  have hw (V : F Two) (hv' : Commute (ev a b U) (ev a b V)) :
      Commute (ev a b (Phi W)) (ev a b V) := by
    have h' := (hv'.pow_left 2).mul_left (hv V)
    rw [inv_pow, mul_inv_cancel_left] at h'
    exact h'
  have hs' : Commute (ev a b (Phi W)) (S (P a b) (P b a)) := by
    have hS : ev a b (S (P x y) (P y x)) = S (P a b) (P b a) := by
      simp only [map_S, map_P, ev_x, ev_y]
    rw [← hS]
    exact hw _ (by rw [hS, he]; exact (Commute.refl _).pow_left _)
  have ht' : Commute (ev a b (Phi W)) (D₀ (P a b) (P b a)) := by
    have hD : ev a b (D₀ (P x y) (P y x)) = D₀ (P a b) (P b a) := by
      simp only [D₀, D, map_pow, map_br, map_P, ev_x, ev_y]
    rw [← hD]
    exact hw _ (by rw [hD, he]; exact hd)
  refine ⟨hs, ht, ht', hs', fun i => ?_⟩
  have hL : ev a b (letter (P x y) (P y x) i) = letter (P a b) (P b a) i := by simp
  rw [← hL]
  apply hw
  rw [hL, he]
  exact ((hd.pow_right _).inv_right.mul_right ((commute_SL _ _ hs).pow_left _)).mul_right
    (hd.pow_right _)

private theorem inner {a b t : G} (f : F I →* F I)
    (hf : ∀ i, FreeGroup.lift (letter a b) (f (FreeGroup.of i)) = cj (letter a b i) t)
    (V : F I) :
    FreeGroup.lift (letter a b) (f V) = cj (FreeGroup.lift (letter a b) V) t := by
  let h := FreeGroup.lift (letter a b)
  have eq : h.comp f = (MulAut.conj t⁻¹).toMonoidHom.comp h := by
    ext i
    simpa only [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      FreeGroup.lift_apply_of, inv_inv, cj] using hf i
  simpa only [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    cj] using DFunLike.congr_fun eq V

private theorem fixed {a b : G} {W : F I} (h : Rel2 U (Phi W) a b)
    (f : F I →* F I) (hf : Gamma f) :
    ev a b (Phi (f W)) = ev a b (Phi W) := by
  induction hf generalizing a b with
  | id => rfl
  | shift hf ih =>
    have ha := actions h
    rw [MonoidHom.comp_apply, eval_Phi]
    rw [inner (t := D₀ (P a b) (P b a)) shift (by
      intro i; simpa only [shift, FreeGroup.lift_apply_of] using letter_shift _ _ ha.torsion i)]
    rw [← eval_Phi, ih h, cj, mul_assoc, ha.shift.eq, inv_mul_cancel_left]
  | scale hf ih =>
    have ha := actions h
    rw [MonoidHom.comp_apply, eval_Phi]
    rw [inner (t := S (P a b) (P b a)) scale (by
      intro i; simpa only [scale, FreeGroup.lift_apply_of] using
        letter_scale _ _ ha.same ha.torsion i)]
    rw [← eval_Phi, ih h, cj, mul_assoc, ha.scale.eq, inv_mul_cancel_left]
  | @flip f _ ih =>
    have ha := actions h
    have hf' : (FreeGroup.lift (letter (P a b) (P b a))).comp flip =
        FreeGroup.lift (letter (P b a) (P a b)) := by
      ext i
      simpa only [flip, FreeGroup.lift_apply_of, MonoidHom.comp_apply, map_inv]
        using letter_flip _ _ ha.torsion i
    rw [MonoidHom.comp_apply, eval_Phi, ← MonoidHom.comp_apply, hf', ← eval_Phi,
      ih (swap h), h.swapW]

theorem rel1_of_rel2 {a b : G} {W : F I} (h : Rel2 U (Phi W) a b) :
    Rel1 W (letter (P a b) (P b a)) := by
  refine ⟨?_, fun i => ?_, fun f hf => ?_⟩
  · rw [← eval_Phi]; exact h.wp
  · rw [← eval_Phi]; exact (actions h).letter i
  · rw [← eval_Phi, ← eval_Phi]; exact fixed h f hf

/-- The map of Lemma 5.4. -/
def induced (W : F I) : G1 W →* G2 U (Phi W) :=
  (rel1_of_rel2 (rel2_q2 U (Phi W))).lift

@[simp] theorem induced_q (W V : F I) :
    induced W (q1 W V) = q2 U (Phi W) (Phi V) := by
  rw [induced, Rel1.lift_q1, ← eval_Phi]
  rw [ev_self]

end MagicWord.StageII
