import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# Conventions and finite presentations

A list of free words records defining relators with their multiplicities.
The quotient uses Mathlib's normal closure. We use right conjugation throughout.
-/

namespace MagicWord

abbrev F (S : Type) := FreeGroup S
abbrev Two := Bool
abbrev p : ℕ := 487
abbrev I := ZMod (487 ^ 2)

def x : F Two := FreeGroup.of false
def y : F Two := FreeGroup.of true

variable {G H S T : Type} [Group G] [Group H]

def cj (a b : G) : G := b⁻¹ * a * b
def br (a b : G) : G := a⁻¹ * b⁻¹ * a * b

def ev (a b : G) : F Two →* G :=
  FreeGroup.lift (fun i : Bool => if i then b else a)

@[simp] theorem ev_x (a b : G) : ev a b x = a := by simp [x, ev]
@[simp] theorem ev_y (a b : G) : ev a b y = b := by simp [y, ev]

@[simp] theorem map_cj (f : G →* H) (a b : G) : f (cj a b) = cj (f a) (f b) := by
  simp [cj]

@[simp] theorem map_br (f : G →* H) (a b : G) : f (br a b) = br (f a) (f b) := by
  simp [br]

theorem map_ev (f : G →* H) (a b : G) (w : F Two) :
    f (ev a b w) = ev (f a) (f b) w := by
  suffices f.comp (ev a b) = ev (f a) (f b) from DFunLike.congr_fun this w
  ext i
  cases i <;> simp [ev]

theorem commute_ev {s a c : G} (ha : Commute s a) (hc : Commute s c) (r : F Two) :
    Commute s (ev a c r) := by
  induction r using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Commute.one_right _
  | of i => cases i <;> simp [ev, ha, hc]
  | inv_of i ih => rw [map_inv]; exact ih.inv_right
  | mul _ _ hr ht => rw [map_mul]; exact hr.mul_right ht

theorem ev_derived {a c : G} (h : Commute a c) {U : F Two} (hu : U ∈ commutator _) :
    ev a c U = 1 := by
  suffices commutator (F Two) ≤ (ev a c).ker from this hu
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ j _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact commute_ev (commute_ev (Commute.refl a) h g).symm
    (commute_ev h.symm (Commute.refl c) g).symm j

abbrev FP (R : List (F S)) := PresentedGroup {w | w ∈ R}
def proj (R : List (F S)) : F S →* FP R := PresentedGroup.mk _

/-- A word substitution induces an embedding precisely when it preserves and
reflects the set of words representing the identity. -/
structure Emb (R : List (F S)) (Q : List (F T)) (f : S → F T) : Prop where
  reflects : ∀ w : F S, proj Q (FreeGroup.lift f w) = 1 ↔ proj R w = 1

/-- Some subgroup of H is a central extension of G. -/
def CentralCover (G H : Type) [Group G] [Group H] : Prop :=
  ∃ (L : Subgroup H) (f : L →* G), Function.Surjective f ∧ f.ker ≤ Subgroup.center L

end MagicWord
