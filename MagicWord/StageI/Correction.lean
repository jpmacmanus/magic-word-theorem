import MagicWord.StageI.Affine
import MagicWord.StageI.Separation

/-!
# The second representation of Lemma 4.11

The image of the free group is nilpotent of class at most two. The second
derived subgroup therefore vanishes, leaving only the elementary commutator A.
-/
namespace MagicWord.StageI

variable {G : Type} [Group G]

def correction (v₁ v₂ : G) (i : I) : G :=
  if i = 0 then v₁ else if bar i = -1 then v₂ else 1

private theorem kills_deep (v₁ v₂ : G) (hc : br v₁ v₂ ∈ Subgroup.center G)
    (w : F I) (hw : w ∈ deep (F I)) :
    FreeGroup.lift (correction v₁ v₂) w = 1 := by
  let H := Subgroup.closure ({v₁,v₂} : Set G)
  let f := FreeGroup.lift (correction v₁ v₂)
  have hm : ModComm v₁ v₂ :=
    modComm_of_br (conj_one_of_central fun a => (Subgroup.mem_center_iff.mp hc a).symm)
  have two (a : G) (ha : a ∈ H) (b : G) (hb : b ∈ H) : ModComm a b := by
    refine closure_mod (s := {v₁,v₂}) ?_ ha
    intro c hc'
    apply Commute.symm
    refine closure_mod (s := {v₁,v₂}) ?_ hb
    intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc' hd
    rcases hc' with rfl | rfl <;> rcases hd with rfl | rfl
    · exact Commute.refl _
    · exact hm.symm
    · exact hm
    · exact Commute.refl _
  have hder : der (der H) ≤ ⊥ := by
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    exact comm_der (fun c hc' => two c hc' b (der_le _ hb)) ha
  have hle : (⊤ : Subgroup (F I)).map f ≤ H := by
    rintro _ ⟨t, ht, rfl⟩
    clear ht
    induction t using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact H.one_mem
    | of i =>
      rw [show f (FreeGroup.of i) = correction v₁ v₂ i from FreeGroup.lift_apply_of]
      unfold correction
      split
      · exact Subgroup.subset_closure (by simp)
      split
      · exact Subgroup.subset_closure (by simp)
      · exact H.one_mem
    | inv_of _ ih => rw [map_inv]; exact H.inv_mem ih
    | mul _ _ h k => rw [map_mul]; exact H.mul_mem h k
  have e := Subgroup.mem_map_of_mem f hw
  unfold deep der at e
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_commutator] at e
  exact Subgroup.mem_bot.mp (hder (der_mono (der_mono hle) e))

private theorem correction_A (v₁ v₂ : G) (hc : br v₁ v₂ ∈ Subgroup.center G)
    (a h : I) (b : Bool) (ha : Good a b) :
    br (signed b (correction v₁ v₂ (a+h)))⁻¹ (signed b (correction v₁ v₂ h)) =
      (if bar a = -1 ∧ h = 0 then br v₁ v₂ else 1) *
      (if bar a = 1 ∧ h = -a then br v₁ v₂ else 1)⁻¹ := by
  have nz : a ≠ 0 := fun e => ha.nz (by rw [e, map_zero])
  have zc := Subgroup.mem_center_iff.mp hc v₁
  by_cases h₀ : h = 0
  · subst h
    by_cases e : bar a = -1
    · simp only [add_zero, correction, e, if_true, ha.at_neg e,
        signed, inv_inv, and_self, zero_eq_neg, nz, and_false, if_false, inv_one, mul_one]
      calc
        _ = v₁ * br v₁ v₂ * v₁⁻¹ := by unfold br; group
        _ = _ := by rw [zc, mul_inv_cancel_right]
    · cases b <;> simp [correction, nz, e, signed, br]
  by_cases h₁ : h = -a
  · subst h
    by_cases e : bar a = 1
    · simp only [add_neg_cancel, correction, h₀, map_neg, e, if_true, ha.at_one e,
        signed, Bool.false_eq_true, if_false, and_false, and_self, one_mul]
      calc
        _ = v₁ * (br v₁ v₂)⁻¹ * v₁⁻¹ := by unfold br; group
        _ = _ := by rw [(show Commute v₁ (br v₁ v₂) from zc).inv_right.eq, mul_inv_cancel_right]
    · cases b <;> simp [correction, h₀, e, signed, br]
  have h₂ : a+h ≠ 0 := by rw [add_comm, Ne, add_eq_zero_iff_eq_neg]; exact h₁
  simp only [h₀, h₁, and_false, if_false, inv_one, one_mul, correction, h₂]
  cases b <;> split_ifs <;> simp [signed, br]

theorem correction_eval (v₁ v₂ : G) (hc : br v₁ v₂ ∈ Subgroup.center G)
    (R : List (F Two)) (W : F Two) (a h : I) (b : Bool) (ha : Good a b) :
    FreeGroup.lift (correction v₁ v₂) (aff a h b (W1 R W)) =
      (if bar a = -1 ∧ h = 0 then br v₁ v₂ else 1) *
      (if bar a = 1 ∧ h = -a then br v₁ v₂ else 1)⁻¹ := by
  have hd : aff a h b (D R W FreeGroup.of) ∈ deep (F I) := by
    rw [map_D]
    exact D_deep _ _ _
  rw [W1, map_mul, map_mul, kills_deep v₁ v₂ hc _ hd, mul_one]
  cases b <;> simpa only [A, aff, map_br, map_inv, FreeGroup.lift_apply_of, signed,
    if_true, Bool.false_eq_true, if_false, mul_one, mul_zero, zero_add]
    using correction_A v₁ v₂ hc a h _ ha

end MagicWord.StageI
