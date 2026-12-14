import MagicWord.Basic

/-!
# The three parser presentations (Definitions 4.1, 5.1, 6.1)

Each parser is a Mathlib presented group. The structures Rel1, Rel2 and
Rel3 are the relations evaluated at an arbitrary family of elements.
-/

namespace MagicWord

def StageI.g : I := 118585

def shift : F I →* F I := FreeGroup.lift fun i => FreeGroup.of (i + 1)
def scale : F I →* F I := FreeGroup.lift fun i => FreeGroup.of (StageI.g * i)
def flip : F I →* F I := FreeGroup.lift fun i => (FreeGroup.of (-i))⁻¹

/-- Positive words in the generators suffice since all three have finite order. -/
inductive Gamma : (F I →* F I) → Prop
  | id : Gamma (MonoidHom.id _)
  | shift {f} : Gamma f → Gamma (MagicWord.shift.comp f)
  | scale {f} : Gamma f → Gamma (MagicWord.scale.comp f)
  | flip {f} : Gamma f → Gamma (MagicWord.flip.comp f)

theorem Gamma.comp {f g} (hf : Gamma f) (hg : Gamma g) : Gamma (f.comp g) := by
  induction hf with
  | id => exact hg
  | shift _ ih => exact .shift ih
  | scale _ ih => exact .scale ih
  | flip _ ih => exact .flip ih

def rels1 (W : F I) : Set (F I) := {r |
  r = W ^ p ∨ (∃ i, r = br W (FreeGroup.of i)) ∨
  ∃ f : F I →* F I, Gamma f ∧ r = f W * W⁻¹}

abbrev G1 (W : F I) := PresentedGroup (rels1 W)
def q1 (W : F I) : F I →* G1 W := PresentedGroup.mk _

structure Rel1 (W : F I) {G : Type} [Group G] (z : I → G) : Prop where
  pow : FreeGroup.lift z W ^ p = 1
  central : ∀ i, Commute (FreeGroup.lift z W) (z i)
  fixed : ∀ f, Gamma f → FreeGroup.lift z (f W) = FreeGroup.lift z W

def theta : F Two →* F Two := ev y x

def rels2 (U W : F Two) : List (F Two) :=
  [x ^ p, y ^ p, W ^ p, theta U * U⁻¹, theta W * W⁻¹,
   br (U ^ p) x, br (U ^ p) y, br (U⁻¹ ^ 2 * W) x, br (U⁻¹ ^ 2 * W) y]

abbrev G2 (U W : F Two) := FP (rels2 U W)
def q2 (U W : F Two) : F Two →* G2 U W := proj _

structure Rel2 (U W : F Two) {G : Type} [Group G] (a b : G) : Prop where
  xp : a ^ p = 1
  yp : b ^ p = 1
  wp : ev a b W ^ p = 1
  swapU : ev b a U = ev a b U
  swapW : ev b a W = ev a b W
  ux : Commute (ev a b U ^ p) a
  uy : Commute (ev a b U ^ p) b
  vx : Commute ((ev a b U)⁻¹ ^ 2 * ev a b W) a
  vy : Commute ((ev a b U)⁻¹ ^ 2 * ev a b W) b

def signed {G : Type} [Group G] (neg : Bool) (a : G) := if neg then a⁻¹ else a

def rels3 (neg : Bool) (W : F Two) : List (F Two) :=
  [cj (x ^ (p + 1)) y * (signed neg (x ^ p))⁻¹, br W y]

abbrev G3 (neg : Bool) (W : F Two) := FP (rels3 neg W)
def q3 (neg : Bool) (W : F Two) : F Two →* G3 neg W := proj _

structure Rel3 (neg : Bool) (W : F Two) {G : Type} [Group G] (a b : G) : Prop where
  bs : cj (a ^ (p + 1)) b = signed neg (a ^ p)
  comm : Commute (ev a b W) b

end MagicWord
