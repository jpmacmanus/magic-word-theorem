import MagicWord.StageII.Arithmetic
import Mathlib.Tactic.NormNum.Prime

/-!
# The groups J and J₀

We use coordinates for two semidirect products with the same cyclic complement.
The multiplication convention gives s t = t² s. Retaining the second coordinate
is essential since the action on the smaller cyclic group has a kernel.
-/

namespace MagicWord.StageII

abbrev Clock := ZMod 57632067

class Doubles (n : ℕ) : Prop where
  law : (2 : ZMod n) ^ (period * p) = 1

instance : Doubles (p ^ 2) where
  law := by rw [pow_mul, two_period, one_pow]

instance : Doubles d where
  law := by
    have h := congrArg (Nat.cast : ℕ → ZMod d) d_succ
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat] at h
    exact h.symm

namespace Affine

def coeff (n : ℕ) (j : Clock) := (2 : ZMod n) ^ j.val

variable {n : ℕ} [Doubles n]

theorem coeff_nat (n : ℕ) [Doubles n] (k : ℕ) : coeff n k = 2 ^ k := by
  unfold coeff
  apply pow_eq_pow_of_modEq _ (Doubles.law (n := n))
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  exact ZMod.natCast_zmod_val _

@[simp] theorem coeff_zero (n : ℕ) : coeff n 0 = 1 := by simp [coeff]
@[simp] theorem coeff_one (n : ℕ) : coeff n 1 = 2 := by
  rw [coeff, show (1 : Clock).val = 1 by rfl, pow_one]

theorem coeff_add (n : ℕ) [Doubles n] (j k : Clock) :
    coeff n (j + k) = coeff n j * coeff n k := by
  conv_lhs => rw [← ZMod.natCast_zmod_val j, ← ZMod.natCast_zmod_val k,
    ← Nat.cast_add, coeff_nat, pow_add]
  rfl

end Affine

@[ext] structure Affine (n : ℕ) where
  offset : ZMod n
  time : Clock

namespace Affine

variable {n : ℕ}

instance : Mul (Affine n) where
  mul u v := ⟨u.offset + coeff n u.time * v.offset, u.time + v.time⟩
instance : One (Affine n) where
  one := ⟨0,0⟩
instance : Inv (Affine n) where
  inv u := ⟨-(coeff n (-u.time) * u.offset), -u.time⟩

@[simp] theorem mul_offset (u v : Affine n) :
    (u*v).offset = u.offset + coeff n u.time * v.offset := rfl
@[simp] theorem mul_time (u v : Affine n) : (u*v).time = u.time + v.time := rfl
@[simp] theorem one_offset : (1 : Affine n).offset = 0 := rfl
@[simp] theorem one_time : (1 : Affine n).time = 0 := rfl

instance [Doubles n] : Group (Affine n) where
  mul_assoc a b c := by apply Affine.ext <;> simp [coeff_add, mul_add, mul_assoc, add_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    change (⟨-(coeff n (-a.time) * a.offset), -a.time⟩ : Affine n) * a = 1
    ext <;> simp

variable [Doubles n]

def s (n : ℕ) : Affine n := ⟨0,1⟩
def t (n : ℕ) : Affine n := ⟨1,0⟩

theorem s_pow (k : ℕ) : s n ^ k = ⟨0, k⟩ := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [s]

theorem t_pow (k : ℕ) : t n ^ k = ⟨k, 0⟩ := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [t]

theorem s_order : (s n ^ period) ^ p = 1 := by
  rw [← pow_mul, s_pow, show ((period * p : ℕ) : Clock) = 0 from ZMod.natCast_self 57632067]; rfl

theorem s_square_order : orderOf ((s n ^ period) ^ 2) = p := by
  letI : Fact (Nat.Prime p) := ⟨by norm_num [p]⟩
  apply orderOf_eq_prime
  · rw [← pow_mul, Nat.mul_comm 2, pow_mul, s_order, one_pow]
  · rw [← pow_mul, s_pow]
    intro h
    have h' : ((period * 2 : ℕ) : Clock) = 0 := congrArg time h
    exact (by decide : ¬ (period * p) ∣ period * 2)
      ((ZMod.natCast_eq_zero_iff ..).mp h')

theorem square : s n * t n = t n ^ 2 * s n := by
  rw [t_pow]; ext <;> simp [s, t]

end Affine

abbrev J₀ := Affine (p ^ 2)
abbrev J := Affine d

private theorem rootIndex_ne : rootIndex ≠ 0 := by
  intro h
  have hd : d = 0 := by rw [← rootIndex_mul, h, zero_mul]
  have h' : 1 < (2 : ℕ) ^ (period * p) :=
    one_lt_pow₀ (by decide) (by decide)
  rw [← d_succ, hd] at h'
  exact (lt_irrefl 1 h')

def includeOffset (i : I) : ZMod d := ↑(rootIndex * i.val)

private theorem includeOffset_nat (i : ℕ) : includeOffset i = ↑(rootIndex * i) := by
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  rw [← rootIndex_mul]
  exact Nat.ModEq.mul_left' _ ((ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val _))

theorem includeOffset_injective : Function.Injective includeOffset := by
  intro i j hij
  have hh := (ZMod.natCast_eq_natCast_iff ..).mp hij
  rw [← rootIndex_mul] at hh
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.mul_left_cancel' rootIndex_ne hh)
  simpa only [ZMod.natCast_zmod_val] using h

open Affine

def includeJ : J₀ →* J where
  toFun u := ⟨includeOffset u.offset, u.time⟩
  map_one' := by ext <;> simp [includeOffset]
  map_mul' u v := by
    ext
    · change includeOffset (u.offset + coeff _ u.time * v.offset) =
        includeOffset u.offset + coeff _ u.time * includeOffset v.offset
      have h : u.offset + coeff _ u.time * v.offset =
          ((u.offset.val + 2 ^ u.time.val * v.offset.val : ℕ) : I) := by
        simp [coeff]
      rw [h, includeOffset_nat]
      simp only [includeOffset, coeff, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, mul_add, mul_left_comm (rootIndex : ZMod d) (2 ^ _)]
    · rfl

theorem includeJ_injective : Function.Injective includeJ :=
  fun _ _ h => Affine.ext (includeOffset_injective (congrArg Affine.offset h))
    (congrArg (Affine.time (n := d)) h)

theorem includeJ_s : includeJ (s (p ^ 2)) = s d := by
  ext <;> simp [includeJ, s, includeOffset]

theorem includeJ_t : includeJ (t (p ^ 2)) = t d ^ rootIndex := by
  rw [t_pow]
  ext
  · change ((rootIndex * (1 : I).val : ℕ) : ZMod d) = ↑rootIndex
    rw [show (1 : I).val = 1 by rfl, mul_one]
  · rfl

end MagicWord.StageII
