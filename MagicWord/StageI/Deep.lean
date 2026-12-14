import MagicWord.StageI.Words
import MagicWord.StageI.Derived

/-!
# The derived subgroup conditions in Construction 4.5
-/

namespace MagicWord.StageI

variable {G : Type} [Group G] {R : List (F Two)} {P : F Two}

theorem C_deep (i : Fin 4) (a b : G) : C i a b ∈ deep G :=
  der_mono (der_mono le_top) (C_mem i a b)

theorem S_deep (P : F Two) : S P ∈ deep (F Two) :=
  ev_mem (C_deep _ _ _) (C_deep _ _ _) P

theorem star_deep (P : F Two) : star P ∈ deep (F Two) := by
  let M := deep (F Two)
  have h {a b : F Two} (ha : a ∈ M) (hb : b ∈ M) : br a b ∈ M :=
    M.mul_mem (M.mul_mem (M.mul_mem (M.inv_mem ha) (M.inv_mem hb)) ha) hb
  exact h (h (S_deep _) (C_deep _ _ _)) (C_deep _ _ _)

theorem tests_deep (hp : P ∈ tests R) : P ∈ deep (F Two) := by
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have h (u : F Two) : cj (S r) u ∈ deep (F Two) := by
    simpa only [cj, inv_inv] using Subgroup.Normal.conj_mem (inferInstance : (deep (F Two)).Normal) _ (S_deep r) u⁻¹
  rcases hr with rfl | rfl | rfl
  · exact S_deep _
  · exact h _
  · exact h _

theorem tests_length (R : List (F Two)) : (tests R).length = 3 * R.length := by
  induction R with
  | nil => rfl
  | cons r R ih => simp [tests] at *; omega

theorem Dplus_mem (R : List (F Two)) (W : F Two) (z : I → G) (H : Subgroup G)
    (h : ∀ P ∈ deep (F Two), ∀ n : ℕ, atPair z P (g^n) ∈ H) : Dplus R W z ∈ H := by
  refine H.mul_mem (H.list_prod_mem ?_) (by simpa using h _ (star_deep W) 0)
  intro v hv
  obtain ⟨⟨P,j⟩, hj, rfl⟩ := List.mem_map.mp hv
  have hp : P ∈ tests R := by
    rw [show P = _ from List.fst_eq_of_mem_zipIdx hj]
    apply List.getElem_mem
  have q := h _ (tests_deep hp)
  exact H.mul_mem (H.mul_mem (q j) (by simpa only [pow_add, omega_def] using q (39447+j)))
    (by simpa only [pow_add, omega_def] using q (39447+(39447+j)))

theorem ev_deep (a b : G) {P : F Two} (hp : P ∈ deep (F Two)) : ev a b P ∈ deep G := by
  have h := Subgroup.mem_map_of_mem (ev a b) hp
  unfold deep der at h
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_commutator] at h
  exact der_mono (der_mono le_top) h

theorem D_deep (R : List (F Two)) (W : F Two) (z : I → G) : D R W z ∈ deep G := by
  have q (t : I → G) := Dplus_mem R W t (deep G) (fun _ h _ => ev_deep _ _ h)
  exact (deep G).mul_mem (q z) ((deep G).inv_mem (q _))

theorem W1_mem (R : List (F Two)) (W : F Two) : W1 R W ∈ commutator (F I) := by
  refine (commutator (F I)).mul_mem ?_ (der_le _ (D_deep R W _))
  simpa only [commutatorElement_def, A, br, inv_inv] using
    Subgroup.commutator_mem_commutator (Subgroup.mem_top (FreeGroup.of (1 : I)))
      (Subgroup.mem_top (FreeGroup.of (0 : I))⁻¹)

end MagicWord.StageI
