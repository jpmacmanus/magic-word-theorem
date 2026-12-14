import MagicWord.FourWords.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Tactic.Ring

/-!
# Wreath product calculations for Section 3

Mathlib writes the shift on the right of the base and uses left actions.
Using the negative of the additive parameter as shift gives the convention
of the paper, namely $f^s(j) = f(j-1)$.
-/

namespace MagicWord.FourWords

open Multiplicative RegularWreathProduct

variable {H R : Type} [Group H] [AddCommGroup R]

abbrev Wreath (H R : Type) [Group H] [AddCommGroup R] := H ≀ᵣ Multiplicative R

/-- The base subgroup. -/
def base : (R → H) →* Wreath H R where
  toFun f := ⟨fun j => f j.toAdd, 1⟩
  map_one' := rfl
  map_mul' f g := by ext j <;> simp

/-- The embedding by constant functions. -/
def diag (R : Type) [AddCommGroup R] : H →* Wreath H R where
  toFun h := base (fun _ => h)
  map_one' := base.map_one
  map_mul' h k := base.map_mul (fun _ => h) (fun _ => k)

theorem diag_injective : Function.Injective (diag R : H →* Wreath H R) := by
  intro h k he
  exact congrArg (fun w : Wreath H R => w.left 1) he

theorem diag_center {h : H} (hh : h ∈ Subgroup.center H) :
    diag R h ∈ Subgroup.center (Wreath H R) := by
  rw [Subgroup.mem_center_iff] at hh ⊢
  intro g
  ext j
  · simp [diag, base, hh]
  · simp [diag, base]

def shift (H : Type) [Group H] (t : R) : Wreath H R := inl (ofAdd (-t))

@[simp] theorem shift_zero : shift H (0 : R) = 1 := by simp [shift]

theorem shift_add (s t : R) : shift H (s + t) = shift H s * shift H t := by
  unfold shift
  rw [neg_add, ← map_mul]
  rfl

@[simp] theorem shift_inv (t : R) : (shift H t)⁻¹ = shift H (-t) := by
  simp [shift, ← map_inv]

theorem shift_pow (t : R) (n : ℕ) : shift H t ^ n = shift H (n • t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, succ_nsmul, shift_add]

theorem cj_shift (f : R → H) (t : R) :
    cj (base f) (shift H t) = base (fun j => f (j - t)) := by
  ext j
  · simp [cj, base, shift, sub_eq_add_neg, add_comm]
  · simp [cj, base, shift]

theorem cj_base (f : R → H) (w : Wreath H R) :
    cj (base f) w = base (fun j => cj (f (w.right.toAdd + j)) (w.left (w.right * ofAdd j))) := by
  ext j
  · simp [cj, base]
  · simp [cj, base]

theorem br_base (f g : R → H) :
    br (base f) (base g) = base (fun j => br (f j) (g j)) :=
  by ext j <;> simp [br, base]

theorem br_shift (f : R → H) (t : R) :
    br (base f) (shift H t) = base (fun j => (f j)⁻¹ * f (j - t)) := by
  rw [show br (base f) (shift H t) = (base f)⁻¹ * cj (base f) (shift H t) by
    unfold br cj; group, cj_shift, ← map_inv, ← map_mul]
  rfl

/-- The first wreath product. -/
abbrev J (H : Type) [Group H] := Wreath H ℤ

def s (H : Type) [Group H] : J H := shift H (1 : ℤ)

def tri (j : ℤ) : ℤ := j * (j + 1) / 2

def f (h : H) : J H := base (fun j => h ^ tri j)

private theorem tri_step (j : ℤ) : tri (j - 1) = tri j - j := by
  unfold tri
  rw [show (j - 1) * (j - 1 + 1) = j * (j + 1) + (-j) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
  ring

theorem br_f_s (h : H) : br (f h) (s H) = base (fun j : ℤ => h ^ (-j)) := by
  rw [f, s, br_shift]
  congr 1
  funext j
  rw [← zpow_neg, ← zpow_add, tri_step]
  congr 1
  ring

theorem forward (h : H) : br (br (f h) (s H)) (s H) = diag ℤ h := by
  rw [br_f_s, s, br_shift]
  change base _ = base (fun _ : ℤ => h)
  congr 1
  funext j
  rw [← zpow_neg, ← zpow_add, show - -j + -(j - 1) = 1 by ring, zpow_one]

theorem reverse (h : H) : br (br (s H) (f h)) (f h) = 1 := by
  rw [show br (s H) (f h) = (br (f h) (s H))⁻¹ by unfold br; group,
    br_f_s, ← map_inv, f, br_base]
  suffices (fun j : ℤ => br ((fun i : ℤ => h ^ (-i))⁻¹ j) (h ^ tri j)) = 1 by
    rw [this, map_one]
  funext j
  simp only [br, Pi.inv_apply, Pi.one_apply, inv_inv]
  rw [← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add]
  rw [show -j + -tri j + - -j + tri j = 0 by ring, zpow_zero]

end MagicWord.FourWords
