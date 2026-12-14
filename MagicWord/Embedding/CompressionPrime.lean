import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Effective choice of a prime and primitive root

Both searches are in the natural numbers with decidable predicates.
The finite field argument proves termination of the second search.
-/

namespace MagicWord.Embedding.Compression

/-- The first prime strictly larger than `n`. -/
def q (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (n + 1))

theorem q_large (n : ℕ) : n < q n :=
  (Nat.find_spec (Nat.exists_infinite_primes (n + 1))).1

theorem q_prime (n : ℕ) : (q n).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (n + 1))).2

private def Generates (m a : ℕ) : Prop :=
  Nat.Coprime m a ∧ ∀ i : Fin m, i.val ≠ 0 → ∃ k : Fin m, a ^ k.val % m = i.val

private instance (m a : ℕ) : Decidable (Generates m a) := by
  unfold Generates
  infer_instance

private theorem exists_generator (m : ℕ) (hm : m.Prime) : ∃ a, Generates m a := by
  letI : Fact m.Prime := ⟨hm⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod m)ˣ)
  refine ⟨(u : ZMod m).val, (ZMod.val_coe_unit_coprime u).symm, ?_⟩
  intro i hi
  have h : (i.val : ZMod m) ≠ 0 := by
    intro he
    apply hi
    rw [← ZMod.val_natCast_of_lt i.isLt, he, ZMod.val_zero]
  let v := Units.mk0 (i.val : ZMod m) h
  obtain ⟨j, hj⟩ : v ∈ Submonoid.powers u := mem_powers_iff_mem_zpowers.mpr (hu v)
  change u ^ j = v at hj
  have hlt : orderOf u ≤ m := by
    apply le_trans (orderOf_le_card_univ (x := u))
    rw [ZMod.card_units]
    exact Nat.sub_le _ _
  refine ⟨⟨j % orderOf u, lt_of_lt_of_le (Nat.mod_lt _ (orderOf_pos u)) hlt⟩, ?_⟩
  change (u : ZMod m).val ^ (j % orderOf u) % m = i.val
  rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val,
    pow_mod_orderOf, hj]
  exact ZMod.val_natCast_of_lt i.isLt

/-- The least natural number generating the nonzero residues modulo `q n`. -/
def g (n : ℕ) : ℕ := Nat.find (exists_generator (q n) (q_prime n))

theorem g_cycle (n i : ℕ) (hi : i < q n) (h : i ≠ 0) : ∃ k : ℕ, g n ^ k % q n = i := by
  obtain ⟨k, hk⟩ := (Nat.find_spec (exists_generator (q n) (q_prime n))).2 ⟨i, hi⟩ h
  exact ⟨k.val, hk⟩

theorem g_unit (n : ℕ) : Nat.Coprime (q n) (g n) :=
  (Nat.find_spec (exists_generator (q n) (q_prime n))).1

end MagicWord.Embedding.Compression
