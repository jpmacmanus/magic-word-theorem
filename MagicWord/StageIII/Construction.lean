import MagicWord.Parsers
import MagicWord.StageIII.Pairs

/-! # Construction 6.3 -/

namespace MagicWord.StageIII
variable {G H : Type} [Group G] [Group H]

def opposite (a q : G) : G := rot q (rot q a)
def value (a q : G) : F Two →* G := ev a (opposite a q)

def E (a q : G) (U W : F Two) : G :=
  value a q U * rot q (value a q (U⁻¹ * W))

def Y : F Two := cj (x ^ 122) y

/-- The same free word is used for both signs of the first relation. -/
def magic (U W : F Two) : F Two := cj (br x Y) y * (E x Y U W)⁻¹

theorem map_rot (f : G →* H) (q a : G) : f (rot q a) = rot (f q) (f a) := by
  simp [rot_apply]

theorem map_E (f : G →* H) (a q : G) (U W : F Two) :
    f (E a q U W) = E (f a) (f q) U W := by
  simp only [E, value, opposite, map_mul, map_rot, map_ev]

theorem magic_eval (a b : G) (U W : F Two) :
    ev a b (magic U W) = rot b (br a (rot b (a ^ 122))) *
      (E a (rot b (a ^ 122)) U W)⁻¹ := by
  simp only [magic, map_mul, map_cj, map_br, ev_x, ev_y, map_inv, map_E, Y, map_pow (ev a b)]
  simp only [rot_apply, cj]

theorem derived_map (f : G →* H) {u : G} (h : u ∈ commutator G) :
    f u ∈ commutator H := by
  have ht := Subgroup.mem_map_of_mem f h
  rw [map_commutator_eq] at ht
  exact Subgroup.commutator_mono le_top le_top ht

theorem derived_br (a b : G) : br a b ∈ commutator G := by
  rw [commutator_def]
  simpa only [commutatorElement_def, inv_inv, br] using
    Subgroup.commutator_mem_commutator (Subgroup.mem_top (a⁻¹)) (Subgroup.mem_top (b⁻¹))

theorem magic_mem {U W : F Two} (hU : U ∈ commutator _) (hW : W ∈ commutator _) :
    magic U W ∈ commutator (F Two) := by
  have hd := derived_br x Y
  have hc : cj (br x Y) y ∈ commutator (F Two) := by
    rw [show cj (br x Y) y = rot y (br x Y) from (rot_apply _ _).symm]
    exact derived_map (rot y).toMonoidHom hd
  exact Subgroup.mul_mem _ hc (Subgroup.inv_mem _ <| Subgroup.mul_mem _
    (derived_map (value x Y) hU) (derived_map (rot Y).toMonoidHom
      (derived_map (value x Y) (Subgroup.mul_mem _ (Subgroup.inv_mem _ hU) hW))))

theorem br_rot (a q : G) : br a q = a⁻¹ * rot q a := by
  simp only [br, rot_apply, mul_assoc]

theorem pairs_magic {a b : G} {U W : F Two} {neg : Bool}
    (h : Rel3 neg (magic U W) a b) :
    Pairs a b (rot b (a ^ 122)) (E a (rot b (a ^ 122)) U W) := by
  have hbs : BS a b := by
    have h₀ := h.bs
    rw [show cj (a ^ (p + 1)) b = rot b (a ^ 488) from (rot_apply _ _).symm] at h₀
    cases neg
    · exact Or.inl h₀
    · exact Or.inr h₀
  have hb := h.comm
  rw [magic_eval] at hb
  refine pairs hbs rfl (br_rot _ _) ?_ hb
  have hq := hbs.power_commutes rfl
  have hc := commute_rot (commute_rot (Commute.pow_self a p) hq) hq
  exact ((commute_ev (Commute.pow_self a p) hc U).mul_right
    (commute_rot (commute_ev (Commute.pow_self a p) hc (U⁻¹ * W)) hq)).symm

end MagicWord.StageIII
