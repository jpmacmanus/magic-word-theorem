import MagicWord.Parsers

/-! # Universal properties of the parser presentations -/

namespace MagicWord

variable {G : Type} [Group G]

theorem br_eq_one (a b : G) : br a b = 1 ↔ Commute a b := by
  rw [br, mul_assoc, mul_assoc, inv_mul_eq_one, eq_inv_mul_iff_mul_eq, eq_comm]
  rfl

theorem ev_self (f : F Two →* G) : ev (f x) (f y) = f := by
  ext i
  cases i <;> simp [ev, x, y]

theorem lift_self {S : Type} (f : F S →* G) : FreeGroup.lift (f ∘ FreeGroup.of) = f := by
  ext
  simp

theorem q1_surjective (W : F I) : Function.Surjective (q1 W) := PresentedGroup.mk_surjective _
theorem q2_surjective (U W : F Two) : Function.Surjective (q2 U W) :=
  PresentedGroup.mk_surjective _
theorem q3_surjective (neg : Bool) (W : F Two) : Function.Surjective (q3 neg W) :=
  PresentedGroup.mk_surjective _

theorem rel1_q1 (W : F I) : Rel1 W (q1 W ∘ FreeGroup.of) := by
  have aux : ∀ r ∈ rels1 W, q1 W r = 1 := fun _ h => PresentedGroup.one_of_mem h
  constructor
  · rw [lift_self, ← map_pow]
    exact aux _ (.inl rfl)
  · intro i
    rw [lift_self, Function.comp_apply, ← br_eq_one, ← map_br]
    exact aux _ (.inr (.inl ⟨i, rfl⟩))
  · intro f hf
    rw [lift_self, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact aux _ (.inr (.inr ⟨f, hf, rfl⟩))

def Rel1.lift {W : F I} {z : I → G} (h : Rel1 W z) : G1 W →* G :=
  PresentedGroup.toGroup (f := z) (by
    intro r hr
    change r = W ^ p ∨ (∃ i, r = br W (FreeGroup.of i)) ∨ ∃ f : F I →* F I, Gamma f ∧ r = f W * W⁻¹ at hr
    rcases hr with hr | ⟨i, hr⟩ | ⟨f, hf, hr⟩
    · rw [hr, map_pow, h.pow]
    · rw [hr, map_br, FreeGroup.lift_apply_of, br_eq_one]
      exact h.central i
    · rw [hr, map_mul, map_inv, h.fixed f hf, mul_inv_cancel])

@[simp] theorem Rel1.lift_q1 {W : F I} {z : I → G} (h : Rel1 W z) (w : F I) :
    h.lift (q1 W w) = FreeGroup.lift z w := rfl

theorem ev_theta (a b : G) (w : F Two) : ev a b (theta w) = ev b a w := by
  rw [theta, map_ev, ev_y, ev_x]

theorem rel2_iff (U W : F Two) (a b : G) :
    (∀ r ∈ rels2 U W, ev a b r = 1) ↔ Rel2 U W a b := by
  simp only [rels2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, map_pow, ev_x, ev_y, map_mul, map_inv, mul_inv_eq_one, ev_theta, map_br, br_eq_one]
  exact ⟨fun ⟨h,i,j,k,l,m,n,o,s⟩ => ⟨h,i,j,k,l,m,n,o,s⟩,
    fun h => ⟨h.xp,h.yp,h.wp,h.swapU,h.swapW,h.ux,h.uy,h.vx,h.vy⟩⟩

theorem rel2_q2 (U W : F Two) : Rel2 U W (q2 U W x) (q2 U W y) := by
  rw [← rel2_iff, ev_self]
  exact fun _ h => PresentedGroup.one_of_mem (rels := {w | w ∈ rels2 U W}) h

def Rel2.lift {U W : F Two} {a b : G} (h : Rel2 U W a b) : G2 U W →* G :=
  PresentedGroup.toGroup (f := fun i : Bool => if i then b else a) ((rel2_iff U W a b).mpr h)

@[simp] theorem Rel2.lift_q2 {U W : F Two} {a b : G} (h : Rel2 U W a b) (w : F Two) :
    h.lift (q2 U W w) = ev a b w := rfl

theorem rel3_iff (neg : Bool) (W : F Two) (a b : G) :
    (∀ r ∈ rels3 neg W, ev a b r = 1) ↔ Rel3 neg W a b := by
  have hs : ev a b (signed neg (x ^ p)) = signed neg (a ^ p) := by
    cases neg <;> simp [signed]
  simp only [rels3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, map_pow, ev_x, ev_y, map_mul, map_inv, mul_inv_eq_one, map_br, br_eq_one, map_cj, hs]
  exact ⟨fun ⟨h,i⟩ => ⟨h,i⟩, fun h => ⟨h.bs,h.comm⟩⟩

theorem rel3_q3 (neg : Bool) (W : F Two) : Rel3 neg W (q3 neg W x) (q3 neg W y) := by
  rw [← rel3_iff, ev_self]
  exact fun _ h => PresentedGroup.one_of_mem (rels := {w | w ∈ rels3 neg W}) h

def Rel3.lift {neg : Bool} {W : F Two} {a b : G} (h : Rel3 neg W a b) : G3 neg W →* G :=
  PresentedGroup.toGroup (f := fun i : Bool => if i then b else a) ((rel3_iff neg W a b).mpr h)

@[simp] theorem Rel3.lift_q3 {neg : Bool} {W : F Two} {a b : G}
    (h : Rel3 neg W a b) (w : F Two) : h.lift (q3 neg W w) = ev a b w := rfl

end MagicWord
