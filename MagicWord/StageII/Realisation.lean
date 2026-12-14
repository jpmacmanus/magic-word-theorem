import MagicWord.StageII.Action
import MagicWord.StageII.Amalgam
import MagicWord.StageII.Forcing
import MagicWord.StageII.Reverse

/-!
# The embedding of Lemma 5.4

We construct the evaluation homomorphism in the opposite direction, into
an overgroup of the first parser. Composing with the map induced by Φ
recovers the original inclusion on every generator.
-/

namespace MagicWord.StageII

open Affine

private theorem in_amalgam (W : F I) (h : orderOf (q1 W W) = p) :
    ∃ (M : Type) (_ : Group M) (k : G1 W →* M) (t s : M), Function.Injective k ∧
      s * t = t ^ 2 * s ∧ Commute s (k (z W 0)) ∧ (s ^ period) ^ p = 1 ∧
      k (q1 W W) = (s ^ period) ^ 2 ∧
      ∀ i : I, cj (k (z W 0)) ((t ^ rootIndex) ^ i.val) = k (z W i) := by
  obtain ⟨M, iM, k, j, hk, hid, hact⟩ := amalgamate (action W) includeJ includeJ_injective
    (q1 W W) f h s_square_order (central W) f_central (action_fix W) (action_f W)
  refine ⟨M, iM, k, j (t d), j (s d), hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, square, map_mul, map_pow]
  · have h' := hact (s (p ^ 2)) (z W 0)
    rw [action_s, includeJ_s, eq_mul_inv_iff_mul_eq] at h'
    exact h'.symm
  · rw [← map_pow, ← map_pow, s_order, map_one]
  · simp only [hid, f, map_pow, includeJ_s]
  · intro i
    have h' := hact (t (p ^ 2) ^ i.val) (z W (0 + i.val))
    rw [action_t W 0, map_pow, includeJ_t, map_pow, map_pow,
      ZMod.natCast_zmod_val, zero_add] at h'
    rw [h', cj]
    group

private structure Model {H : Type} [Group H] (W : F I) (k : G1 W →* H) (a b : H) : Prop where
  xp : a ^ p = 1
  yp : b ^ p = 1
  same : S (P b a) (P a b) = S (P a b) (P b a)
  order : (S (P a b) (P b a) ^ period) ^ p = 1
  square : k (q1 W W) = (S (P a b) (P b a) ^ period) ^ 2
  letters : ∀ i, letter (P a b) (P b a) i = k (z W i)

private theorem exists_model (W : F I) (h : orderOf (q1 W W) = p) :
    ∃ (H : Type) (_ : Group H) (k : G1 W →* H) (a b : H), Function.Injective k ∧
      Model W k a b := by
  obtain ⟨M, _, k, t, s, hk, ht, hc, hs, he, hz⟩ := in_amalgam W h
  obtain ⟨H, iH, i, a, b, hi, ha, hb, hd, hs₁, hs₂, hl⟩ := realise_pair t s (k (z W 0)) ht hc
  refine ⟨H, iH, i.comp k, a, b, hi.comp hk, ha, hb, hs₂.trans hs₁.symm, ?_, ?_, ?_⟩
  · rw [hs₁, ← map_pow, ← map_pow, hs, map_one]
  · rw [hs₁, MonoidHom.comp_apply, he, map_pow, map_pow]
  · intro r
    rw [letter, D₀, hd, hl, MonoidHom.comp_apply, ← hz r, map_cj, map_pow, map_pow]

namespace Model

variable {H : Type} [Group H] {W : F I} {k : G1 W →* H} {a b : H}

private theorem evaluates (h : Model W k a b) (V : F I) :
    ev a b (Phi V) = k (q1 W V) := by
  rw [eval_Phi]
  have h' : FreeGroup.lift (letter (P a b) (P b a)) = k.comp (q1 W) := by
    ext i
    rw [FreeGroup.lift_apply_of, h.letters]
    rfl
  rw [h', MonoidHom.comp_apply]

private theorem switched (h : Model W k a b) (V : F I) :
    ev b a (Phi V) = k (q1 W (flip V)) := by
  have ht := D_order _ _ h.same (by rw [h.order]; exact Commute.one_left _)
  rw [eval_Phi]
  have h' : FreeGroup.lift (letter (P b a) (P a b)) = (k.comp (q1 W)).comp flip := by
    ext i
    rw [FreeGroup.lift_apply_of, ← letter_flip _ _ ht, h.letters, MonoidHom.comp_apply,
      flip, FreeGroup.lift_apply_of, map_inv]
    rfl
  rw [h', MonoidHom.comp_apply, MonoidHom.comp_apply]

private theorem relations (h : Model W k a b) : Rel2 U (Phi W) a b := by
  have hu : ev a b U = S (P a b) (P b a) ^ period := by rw [eval_U, h.same, alt_self]
  have hv : (ev a b U)⁻¹ ^ 2 * ev a b (Phi W) = 1 := by
    rw [hu, h.evaluates, h.square, inv_pow, inv_mul_cancel]
  refine ⟨h.xp, h.yp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hw := (rel1_q1 W).pow
    rw [lift_self] at hw
    rw [h.evaluates, ← map_pow, hw, map_one]
  · rw [eval_U, eval_U, h.same]
  · rw [h.switched, h.evaluates]
    exact congrArg k (q_fixed (W := W) (.flip .id))
  · rw [hu, h.order]; exact Commute.one_left _
  · rw [hu, h.order]; exact Commute.one_left _
  · rw [hv]; exact Commute.one_left _
  · rw [hv]; exact Commute.one_left _

end Model

/-- Lemma 5.4, second assertion. -/
theorem induced_injective (W : F I) (h : orderOf (q1 W W) = p) :
    Function.Injective (induced W) := by
  obtain ⟨H, _, k, a, b, hk, hM⟩ := exists_model W h
  have he : hM.relations.lift.comp (induced W) = k := by
    apply MonoidHom.ext
    intro g
    obtain ⟨V, rfl⟩ := q1_surjective W g
    rw [MonoidHom.comp_apply, induced_q, Rel2.lift_q2, hM.evaluates]
  intro r u hru
  apply hk
  rw [← he, MonoidHom.comp_apply, MonoidHom.comp_apply, hru]

end MagicWord.StageII
