import MagicWord.FourWords.Model
import Mathlib.Tactic.NormNum.Prime

/-!
# Proposition 3.2

The four words are defined in `MagicWord.FourWords.Basic`. This file exhibits
the overgroup and the two elements at which the prescribed values are attained.
-/

namespace MagicWord.FourWords

variable {H : Type} [Group H] (h : Fin 4 → H)

/-- Each point receives exactly one nonidentity candidate in the ordered product. -/
private theorem sweep {G : Type} [Group G] (t : Z) (g : G) :
    ((List.range p).map fun (n : ℕ) => fun j : Z => if j - (n : Z) = t then g else 1).prod =
    (fun _ => g) := by
  funext j
  let evj := Pi.evalMonoidHom (fun _ : Z => G) j
  let d (n : ℕ) := if j - (n : Z) = t then g else 1
  let n := (j - t).val
  have hn : n ∈ List.range p := List.mem_range.mpr (ZMod.val_lt _)
  have he : (n : Z) = j - t := ZMod.natCast_zmod_val _
  have unique (m : ℕ) (hne : m ≠ n) (hm : m ∈ List.range p) : d m = 1 := by
    refine if_neg (fun e => hne ?_)
    rw [show n = (j - t).val by rfl, ← e, sub_sub_cancel, ZMod.val_natCast_of_lt (List.mem_range.mp hm)]
  change evj ((List.range p).map fun (n : ℕ) => fun j : Z => if j - (n : Z) = t then g else 1).prod = g
  rw [map_list_prod, List.map_map]
  change ((List.range p).map d).prod = g
  rw [List.prod_map_eq_pow_single n _ unique, List.count_eq_one_of_mem List.nodup_range hn, pow_one]
  simp [d, he]

/-- Square roots of the two shifts, since $2\cdot244=1+p$. -/
def a (_h : Fin 4 → H) : Real H := u H ^ 244

def b : Real H := v h ^ 244

theorem a_sq : a h ^ 2 = u H := by
  rw [a, ← pow_mul, show (244 : ℕ) * 2 = p + 1 by decide, pow_succ, u_period, one_mul]

theorem b_sq : b h ^ 2 = v h := by
  rw [b, ← pow_mul, show (244 : ℕ) * 2 = p + 1 by decide, pow_succ, v_period, one_mul]

theorem a_pow : a h ^ p = 1 := by
  rw [a, ← pow_mul, Nat.mul_comm, pow_mul, u_period, one_pow]

theorem b_pow : b h ^ p = 1 := by
  rw [b, ← pow_mul, Nat.mul_comm, pow_mul, v_period, one_pow]

theorem a_order : orderOf (a h) = p := by
  haveI : Fact p.Prime := ⟨by norm_num [p]⟩
  refine orderOf_eq_prime (a_pow h) ?_
  intro e
  have eq := a_sq h
  rw [e, one_pow] at eq
  have eq' := congrArg (fun w : Real H => w.right.toAdd) eq
  change (0 : Z) = -1 at eq'
  exact (by decide : (0 : Z) ≠ -1) eq'

theorem b_order : orderOf (b h) = p := by
  haveI : Fact p.Prime := ⟨by norm_num [p]⟩
  refine orderOf_eq_prime (b_pow h) ?_
  intro e
  have eq := b_sq h
  rw [e, one_pow] at eq
  have eq' := v_right h
  rw [← eq] at eq'
  exact (by decide : (0 : Z) ≠ -2) eq'

theorem C_ab (i : Fin 4) : C i (a h) (b h) = inc (h i) := by
  rw [C, a_sq, b_sq, V_uv]
  simp only [u_pow, cj_shift]
  refine Eq.trans ?_ (congrArg base (sweep (r i : Z) (diag ℤ (h i))))
  simp only [map_list_prod, List.map_map, Function.comp_def]

private theorem collapse {G : Type} [Group G] (i : Fin 4) (x y : G)
    (e : V i (x ^ 2) (y ^ 2) = 1) : C i x y = 1 := by
  unfold C
  rw [e]
  simp [cj]

theorem C_ba (i : Fin 4) : C i (b h) (a h) = 1 :=
  collapse _ _ _ (by rw [a_sq, b_sq, V_vu])

theorem C_inv_ab (i : Fin 4) : C i (a h)⁻¹ (b h)⁻¹ = 1 :=
  collapse _ _ _ (by rw [inv_pow, inv_pow, a_sq, b_sq, V_inv_uv])

theorem C_inv_ba (i : Fin 4) : C i (b h)⁻¹ (a h)⁻¹ = 1 :=
  collapse _ _ _ (by rw [inv_pow, inv_pow, a_sq, b_sq, V_inv_vu])

end MagicWord.FourWords
