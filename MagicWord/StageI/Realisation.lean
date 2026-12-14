import MagicWord.StageI.Character
import MagicWord.StageI.Correction
import MagicWord.StageI.Model
import MagicWord.StageI.Readout
import MagicWord.CoverMaps

/-! # Recovery of the input group and the order of the clever word -/

namespace MagicWord.StageI

variable {G H : Type} [Group G] [Group H] {R : List (F Two)} {W : F Two}

/-- The relations are central on the image, and the map to that image has
kernel contained in the input relation subgroup. Thus this image covers
the input group with central kernel. -/
private theorem cover_of_evaluation (f : F Two →* H)
    (hker : ∀ w, f w = 1 → proj R w = 1)
    (hc : ∀ r ∈ R, ∀ w, Commute (f r) (f w)) : CentralCover (FP R) H := by
  refine cover_of_maps f (proj R) (PresentedGroup.mk_surjective _) hker ?_
  have h : Subgroup.normalClosure {w | w ∈ R} ≤
      (Subgroup.center f.range).comap f.rangeRestrict := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    apply Subgroup.mem_center_iff.mpr
    intro u
    obtain ⟨w, rfl⟩ := f.rangeRestrict_surjective u
    exact Subtype.ext (hc r hr w).symm.eq
  intro w hw t
  have he := Subgroup.mem_center_iff.mp (h (PresentedGroup.mk_eq_one_iff.mp hw))
  exact (congrArg Subtype.val (he (f.rangeRestrict t))).symm

/-- Read the two distinguished positions in the quotient by the cyclic
central subgroup. All translates of the clever word die in this quotient. -/
private theorem recover (X Y Z : G) (j : FP R →* G) (hz : Z ∈ Subgroup.center G)
    (hd : ∀ w, j w ∈ Subgroup.zpowers Z → w = 1)
    (hx : C 0 X Y = j (proj R x)) (hy : C 1 X Y = j (proj R y))
    (ht : ∀ P ∈ tests R, Reads P X Y 1) (hs : Reads (star W) X Y Z) :
    let z := q1 (W1 R W) ∘ FreeGroup.of
    ∀ w, ev (K z 0) (K z 1) w = 1 → proj R w = 1 := by
  intro z
  let L := Subgroup.zpowers Z
  have le : L ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hz
  letI : L.Normal := ⟨fun l hl r => by
    rw [Subgroup.mem_center_iff.mp (le hl), mul_inv_cancel_right]
    exact hl⟩
  let π := QuotientGroup.mk' L
  let r := π ∘ readout X Y
  have kill (f : F I →* F I) (hf : Gamma f) : FreeGroup.lift r (f (W1 R W)) = 1 := by
    have e : FreeGroup.lift r = π.comp (FreeGroup.lift (readout X Y)) := by
      ext i; simp [r]
    obtain ⟨a,h,b,ha,rfl⟩ := affine hf
    rw [e, MonoidHom.comp_apply, readout_eval ht hs a h b ha]
    have hπ : π Z = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers Z)
    split_ifs <;> simp [hπ]
  have h₁ : FreeGroup.lift r (W1 R W) = 1 := kill _ Gamma.id
  have rel : Rel1 (W1 R W) r := by
    refine ⟨by rw [h₁, one_pow], fun i => ?_, fun f hf => (kill f hf).trans h₁.symm⟩
    rw [h₁]; exact Commute.one_left _
  have key (i : Fin 4) : rel.lift (K z i) = π (C i X Y) := by
    have e (a : I) : rel.lift (z a) = π (readout X Y a) := by
      rw [show z a = q1 (W1 R W) (FreeGroup.of a) by rfl, Rel1.lift_q1,
        FreeGroup.lift_apply_of]
      rfl
    rw [K, map_C, map_inv, map_inv, e, e, map_C]
    simp [readout, show (487 : I) ≠ 0 by decide]
  intro w hw
  have he := congrArg rel.lift hw
  rw [map_ev, key, key, hx, hy, ← map_ev, ← map_ev, ev_self, map_one] at he
  exact hd (proj R w) ((QuotientGroup.eq_one_iff _).mp he)

/-- The nontrivial-input direction of Theorem 4.2 for the bounded presentation.
The hypothesis on the evaluations is Lemma 4.8. -/
theorem realise (hw : proj R W ≠ 1)
    (hc : let z := q1 (W1 R W) ∘ FreeGroup.of
          ∀ r ∈ R, ∀ w, Commute (ev (K z 0) (K z 1) r) (ev (K z 0) (K z 1) w)) :
    CentralCover (FP R) (G1 (W1 R W)) ∧ orderOf (q1 (W1 R W) (W1 R W)) = p := by
  obtain ⟨G, inst, X, Y, v₁, v₂, j, _, hz, ho, hd, hx, hy, ht, hs⟩ := model hw
  refine ⟨cover_of_evaluation _ (recover X Y _ j hz hd hx hy ht hs) hc, ?_⟩
  exact character _ _ hz ho (FreeGroup.lift (readout X Y)) (FreeGroup.lift (correction v₁ v₂))
    fun a h b ha => ⟨readout_eval ht hs a h b ha, correction_eval v₁ v₂ hz R W a h b ha⟩

end MagicWord.StageI
