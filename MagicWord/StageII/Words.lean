import MagicWord.FourWords.Basic
import Mathlib.Tactic.Group

/-!
# The substitution of Construction 5.3

All the auxiliary words are written polymorphically, so the change of variables can
be applied both in the free group and in a group realising the parser presentation.
The exponent `rootIndex` is left as an arithmetic expression. Expanding the numerator
already requires over 57 million binary digits.
-/

namespace MagicWord.StageII

variable {G H : Type} [Group G] [Group H]

def period : ℕ := 243 * p
/-- As with `half` below, the equation is exposed while computation stays suspended. -/
opaque full : {n : ℕ // n = period * p} := ⟨_, rfl⟩
def d : ℕ := 2 ^ full.val - 1
def rootIndex : ℕ := d / p ^ 2

def P (a b : G) := C 0 a b * C 1 b a
def D (a b : G) := br a b
def X (a b : G) := D a b * a * D a b
def Y (a b : G) := X b a
def S (a b : G) := X a b * Y a b
def L (a b : G) := X a b * (Y a b)⁻¹
/-- The closed exponent is sealed to prevent kernel reduction of the expanded free word. -/
opaque half : {n : ℕ // n = (period - 1) / 2} := ⟨_, rfl⟩
def alt (a b : G) := (a * b) ^ half.val * a
def D₀ (a b : G) := D a b ^ rootIndex
def letter (a b : G) (i : I) := cj (L a b) (D₀ a b ^ i.val)

def U : F Two := alt (S (P x y) (P y x)) (S (P y x) (P x y))
def Phi : F I →* F Two := FreeGroup.lift (letter (P x y) (P y x))

@[simp] theorem map_P (f : G →* H) (a b : G) : f (P a b) = P (f a) (f b) := by
  simp only [P, map_mul, map_C]

@[simp] theorem map_letter (f : G →* H) (a b : G) (i : I) :
    f (letter a b i) = letter (f a) (f b) i := by
  simp only [letter, cj, L, X, Y, D₀, D, br, map_pow, map_inv, map_mul]

@[simp] theorem map_S (f : G →* H) (a b : G) : f (S a b) = S (f a) (f b) := by
  simp only [S, X, Y, D, map_br, map_mul]

@[simp] theorem map_alt (f : G →* H) (a b : G) : f (alt a b) = alt (f a) (f b) := by
  simp only [alt, map_mul, map_pow]

@[simp] theorem eval_U (a b : G) :
    ev a b U = alt (S (P a b) (P b a)) (S (P b a) (P a b)) := by
  simp only [U, map_alt, map_S, map_P, ev_x, ev_y]

@[simp] theorem Phi_of (i : I) :
    Phi (FreeGroup.of i) = letter (P x y) (P y x) i := by simp [Phi]

@[simp] theorem eval_Phi (a b : G) (W : F I) :
    ev a b (Phi W) = FreeGroup.lift (letter (P a b) (P b a)) W := by
  change ((ev a b).comp Phi) W = _
  suffices (ev a b).comp Phi = FreeGroup.lift (letter (P a b) (P b a)) by rw [this]
  apply FreeGroup.ext_hom
  intro i
  simp

theorem P_mem (a b : G) : P a b ∈ commutator G :=
  (commutator G).mul_mem (C_mem_commutator _ _ _) (C_mem_commutator _ _ _)

theorem X_mem (a b : G) (ha : a ∈ commutator G) (hb : b ∈ commutator G) :
    X a b ∈ commutator G := by
  have hd : D a b ∈ commutator G :=
    (commutator G).mul_mem ((commutator G).mul_mem ((commutator G).mul_mem
      ((commutator G).inv_mem ha) ((commutator G).inv_mem hb)) ha) hb
  exact (commutator G).mul_mem ((commutator G).mul_mem hd ha) hd

theorem S_mem (a b : G) (ha : a ∈ commutator G) (hb : b ∈ commutator G) :
    S a b ∈ commutator G :=
  (commutator G).mul_mem (X_mem a b ha hb) (X_mem b a hb ha)

theorem U_mem : U ∈ commutator (F Two) :=
  (commutator _).mul_mem ((commutator _).pow_mem
    ((commutator _).mul_mem (S_mem _ _ (P_mem _ _) (P_mem _ _))
      (S_mem _ _ (P_mem _ _) (P_mem _ _))) _) (S_mem _ _ (P_mem _ _) (P_mem _ _))

theorem letter_mem (a b : G) (ha : a ∈ commutator G) (hb : b ∈ commutator G) (i : I) :
    letter a b i ∈ commutator G :=
  Subgroup.Normal.conj_mem' (H := commutator G) inferInstance (L a b)
    ((commutator G).mul_mem (X_mem a b ha hb) ((commutator G).inv_mem (X_mem b a hb ha)))
    (D₀ a b ^ i.val)

theorem Phi_mem (W : F I) : Phi W ∈ commutator (F Two) := by
  induction W using FreeGroup.induction_on with
  | C1 => simp
  | inv_of i ih => rw [map_inv]; exact (commutator _).inv_mem ih
  | mul a b h k => rw [map_mul]; exact (commutator _).mul_mem h k
  | of i =>
    rw [Phi_of]
    exact letter_mem _ _ (P_mem x y) (P_mem y x) i

theorem D_swap (a b : G) : D b a = (D a b)⁻¹ := by simp [D, br, mul_assoc]
theorem D₀_swap (a b : G) : D₀ b a = (D₀ a b)⁻¹ := by rw [D₀, D_swap, inv_pow]; rfl
theorem L_swap (a b : G) : L b a = (L a b)⁻¹ := by simp [L, Y]

theorem alt_self (a : G) : alt a a = a ^ period := by
  rw [alt, half.property, ← sq, ← pow_mul, ← pow_succ]
  rfl

end MagicWord.StageII
