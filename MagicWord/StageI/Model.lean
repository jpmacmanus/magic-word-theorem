import MagicWord.StageI.Reads
import MagicWord.FourWords
import MagicWord.FourWords.Detector

/-!
# The overgroup in Lemma 4.10

We first adjoin the uniform test from Proposition 3.1, then encode the four
specified elements with Proposition 3.2. This establishes the evaluations
needed before choosing the images of the letters indexed by $I$.
-/

namespace MagicWord.StageI

variable {R : List (F Two)} {W : F Two} {G : Type} [Group G]

private theorem test_eval {P : F Two} (hp : P ∈ tests R) (u v : G)
    (he : ∀ r ∈ R, ev (C 0 u v) (C 1 u v) r = 1) : ev u v P = 1 := by
  obtain ⟨r, hr, hP⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl <;> simp [he _ hr, cj]

private theorem eval_one (r : F Two) : ev (1 : G) 1 r = 1 := by
  have h := ev_self (1 : F Two →* G)
  simp only [MonoidHom.one_apply] at h
  rw [h, MonoidHom.one_apply]

private theorem read_test {P : F Two} (hp : P ∈ tests R)
    (H : Type) [Group H] (t : Fin 4 → H) (j : FP R →* FourWords.Real H)
    (h₀ : FourWords.inc (t 0) = j (proj R x))
    (h₁ : FourWords.inc (t 1) = j (proj R y)) :
    Reads P (FourWords.a t) (FourWords.b t) 1 := by
  refine ⟨der_le _ (tests_deep hp), test_eval hp _ _ ?_, test_eval hp _ _ ?_,
    test_eval hp _ _ ?_, test_eval hp _ _ ?_⟩
  · intro r hr
    rw [FourWords.C_ab, FourWords.C_ab, h₀, h₁, ← map_ev, ev_self,
      show proj R r = 1 from PresentedGroup.one_of_mem hr, map_one]
  · intro r _; rw [FourWords.C_ba, FourWords.C_ba, eval_one]
  · intro r _; rw [FourWords.C_inv_ab, FourWords.C_inv_ab, eval_one]
  · intro r _; rw [FourWords.C_inv_ba, FourWords.C_inv_ba, eval_one]

theorem model (hw : proj R W ≠ 1) :
    ∃ (G : Type) (_ : Group G) (X Y v₁ v₂ : G) (j : FP R →* G),
      Function.Injective j ∧ br v₁ v₂ ∈ Subgroup.center G ∧ orderOf (br v₁ v₂) = p ∧
      (∀ w, j w ∈ Subgroup.zpowers (br v₁ v₂) → w = 1) ∧
      C 0 X Y = j (proj R x) ∧ C 1 X Y = j (proj R y) ∧
      (∀ P ∈ tests R, Reads P X Y 1) ∧ Reads (star W) X Y (br v₁ v₂) := by
  let H := Detector.Real (FP R)
  let t : Fin 4 → H := fun i =>
    if i = 0 then Detector.inc (proj R x)
    else if i = 1 then Detector.inc (proj R y)
    else if i = 2 then Detector.v₁ (FP R)
    else Detector.v₂ (FP R)
  let j := FourWords.inc.comp (Detector.inc : FP R →* H)
  have hz : br (FourWords.inc (t 2)) (FourWords.inc (t 3)) =
      FourWords.inc (Detector.z (FP R)) :=
    (map_br FourWords.inc (t 2) (t 3)).symm.trans (congrArg FourWords.inc Detector.comm)
  refine ⟨FourWords.Real H, inferInstance, FourWords.a t, FourWords.b t, FourWords.inc (t 2),
    FourWords.inc (t 3), j, FourWords.inc_injective.comp Detector.inc_injective,
    ?_, ?_, ?_, FourWords.C_ab t 0, FourWords.C_ab t 1,
    fun _ hp => read_test hp H t j rfl rfl, ?_⟩
  · rw [hz]
    exact FourWords.inc_center Detector.z_center
  · rw [hz, orderOf_injective _ FourWords.inc_injective, Detector.z_order]
  · intro w h
    rw [hz] at h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← map_zpow] at hn
    exact Detector.disjoint (Subgroup.mem_zpowers_iff.mpr ⟨n, FourWords.inc_injective hn⟩)
  refine ⟨der_le _ (star_deep W), ?_, ?_, ?_, ?_⟩
  · rw [ev_star, FourWords.C_ab, FourWords.C_ab, FourWords.C_ab, FourWords.C_ab, hz,
      ← map_ev, ← map_br, ← map_br]
    change FourWords.inc (br (br (ev (Detector.inc (proj R x)) (Detector.inc (proj R y)) W)
      (Detector.v₁ (FP R))) (Detector.v₂ (FP R))) = _
    rw [← map_ev, ev_self, Detector.detect hw]
  · simp only [ev_star, FourWords.C_ba, eval_one, br, inv_one, one_mul]
  · simp only [ev_star, FourWords.C_inv_ab, eval_one, br, inv_one, one_mul]
  · simp only [ev_star, FourWords.C_inv_ba, eval_one, br, inv_one, one_mul]

end MagicWord.StageI
