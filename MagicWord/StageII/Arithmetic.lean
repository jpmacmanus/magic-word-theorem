import MagicWord.StageII.Words
import MagicWord.Parsers
import Mathlib.GroupTheory.OrderOfElement

/-! # The arithmetic of Construction 5.3 -/

namespace MagicWord.StageII

open StageI

private theorem mod_pow (n : ℕ) (k : ℕ) : (n : I) ^ k = ((n ^ k % (p ^ 2)) : ℕ) := by
  rw [← Nat.cast_pow, ← ZMod.val_natCast, ZMod.natCast_zmod_val]

theorem two_period : (2 : I) ^ period = 1 := by
  have ht : (2 : I) ^ 243 = 139283 := by
    rw [← (Nat.cast_two (R := I)), mod_pow]; rfl
  have hm : (139283 : I) ^ 243 = 167529 := by
    rw [show (139283 : I) = ((139283 : ℕ) : I) by rfl, mod_pow]; rfl
  rw [period, pow_mul, ht, show p = 2 * 243 + 1 by rfl, pow_succ, pow_mul', hm]
  decide

theorem twice_g : (2 : I) * g = 1 := by decide

theorem g_period : g ^ period = 1 := by
  calc
    _ = (2 : I) ^ period * g ^ period := by rw [two_period, one_mul]
    _ = 1 := by rw [← mul_pow, twice_g, one_pow]

theorem d_succ : d + 1 = 2 ^ (period * p) := by
  rw [← full.property]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

theorem modulus_dvd : p ^ 2 ∣ d := by
  apply (ZMod.natCast_eq_zero_iff d (p ^ 2)).mp
  have h : ((d + 1 : ℕ) : I) = 1 := by
    rw [d_succ, Nat.cast_pow, Nat.cast_ofNat, pow_mul, two_period, one_pow]
  rw [Nat.cast_add, Nat.cast_one] at h
  exact add_right_cancel (h.trans (zero_add (1 : I)).symm)

theorem rootIndex_mul : rootIndex * p ^ 2 = d :=
  Nat.div_mul_cancel modulus_dvd

variable {G : Type} [Group G] {t : G}

/-- Exponentiation by an index, using the canonical representative from 0 to p²-1. -/
theorem pow_index (ht : t ^ (p ^ 2) = 1) (i : I) (n : ℕ) (hn : (n : I) = i) :
    t ^ i.val = t ^ n := by
  apply pow_eq_pow_of_modEq _ ht
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [ZMod.natCast_zmod_val, hn]

theorem pow_index_add (ht : t ^ (p ^ 2) = 1) (i j : I) :
    t ^ (i+j).val = t ^ i.val * t ^ j.val := by
  rw [← pow_add]
  exact pow_index ht _ _ (by simp)

theorem pow_index_neg (ht : t ^ (p ^ 2) = 1) (i : I) :
    t ^ (-i).val = (t ^ i.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_index_add ht, neg_add_cancel]
  simp

end MagicWord.StageII
