import MagicWord.Parsers
import MagicWord.FourWords.Basic
import MagicWord.StageI.Arithmetic

/-!
# The clever word

Construction 4.5. The input is the bounded presentation of §4.1. All substitutions
are written using evaluation in a group, so the same formula describes both the
word (at the free generators) and every specialisation of it.
-/

namespace MagicWord.StageI

variable {G H : Type} [Group G] [Group H]

/-- The substitution of the first two words from Proposition 3.2. -/
def S (r : F Two) : F Two := ev (C 0 x y) (C 1 x y) r

/-- Three tests for each defining relator, in order. -/
def tests (R : List (F Two)) : List (F Two) :=
  R.flatMap fun r => [S r, cj (S r) x, cj (S r) y]

def star (W : F Two) : F Two := br (br (S W) (C 2 x y)) (C 3 x y)

def N (z : I → G) (j : I) : G := (z j)⁻¹ * z 0 * (z (-j))⁻¹

def iota (z : I → G) (i : I) : G := (z (-i))⁻¹

/-- The factor denoted by $P[u]$ in §4.2. -/
def atPair (z : I → G) (P : F Two) (u : I) : G :=
  ev (N z u) (N z (488 * u)) P

def orbit (z : I → G) (P : F Two) (u : I) : G :=
  atPair z P u * atPair z P (ω * u) * atPair z P (ω * (ω * u))

def Dplus (R : List (F Two)) (W : F Two) (z : I → G) : G :=
  (((tests R).zipIdx 1).map fun t => orbit z t.1 (g ^ t.2)).prod * atPair z (star W) 1

def D (R : List (F Two)) (W : F Two) (z : I → G) : G :=
  Dplus R W z * (Dplus R W (iota z))⁻¹

def A (z : I → G) : G := br (z 1)⁻¹ (z 0)

def W1 (R : List (F Two)) (W : F Two) : F I :=
  A FreeGroup.of * D R W FreeGroup.of

/-- The two recovery words $K_1,K_2$ at a family of letters. -/
def K (z : I → G) (i : Fin 4) : G := C i (z 0)⁻¹ (z 487)⁻¹

@[simp] theorem ev_S (a b : G) (r : F Two) :
    ev a b (S r) = ev (C 0 a b) (C 1 a b) r := by
  simp [S, map_ev]

@[simp] theorem ev_star (a b : G) (w : F Two) :
    ev a b (star w) = br (br (ev (C 0 a b) (C 1 a b) w) (C 2 a b)) (C 3 a b) := by
  simp [star, br]

@[simp] theorem map_N (f : G →* H) (z : I → G) (u : I) :
    f (N z u) = N (f ∘ z) u := by simp [N]

@[simp] theorem map_atPair (f : G →* H) (z : I → G) (P : F Two) (u : I) :
    f (atPair z P u) = atPair (f ∘ z) P u := by simp [atPair, map_ev]

@[simp] theorem map_orbit (f : G →* H) (z : I → G) (P : F Two) (u : I) :
    f (orbit z P u) = orbit (f ∘ z) P u := by simp [orbit]

@[simp] theorem map_Dplus (f : G →* H) (R : List (F Two)) (W : F Two) (z : I → G) :
    f (Dplus R W z) = Dplus R W (f ∘ z) := by
  simp [Dplus, map_list_prod, Function.comp_def]

@[simp] theorem map_D (f : G →* H) (R : List (F Two)) (W : F Two) (z : I → G) :
    f (D R W z) = D R W (f ∘ z) := by
  have h : f ∘ iota z = iota (f ∘ z) := by ext; simp [iota]
  simp [D, h]

@[simp] theorem lift_W1 (z : I → G) (R : List (F Two)) (W : F Two) :
    FreeGroup.lift z (W1 R W) = A z * D R W z := by
  have h : (FreeGroup.lift z ∘ FreeGroup.of) = z := by ext; simp
  simp [W1, A, br, h]

@[simp] theorem iota_iota (z : I → G) : iota (iota z) = z := by
  ext; simp [iota]

@[simp] theorem N_iota (z : I → G) (u : I) : N (iota z) u = (N z u)⁻¹ := by
  simp [N, iota, mul_assoc]

@[simp] theorem D_iota (R : List (F Two)) (w : F Two) (z : I → G) :
    D R w (iota z) = (D R w z)⁻¹ := by simp [D]

end MagicWord.StageI
