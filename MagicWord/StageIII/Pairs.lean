import MagicWord.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Data.Int.GCD

/-!
# The two pairs of generators
Throughout this section the right action of `q` is written `rot q`.  We work in
an arbitrary model of the two relations.  This keeps the calculations in
Lemma 6.5 independent of the implementation of a presented group.
-/

namespace MagicWord.StageIII
variable {G : Type} [Group G]

/-- Right conjugation as a multiplicative equivalence. -/
def rot (q : G) : G ≃* G := MulAut.conj q⁻¹

theorem rot_apply (q a : G) : rot q a = q⁻¹ * a * q := by
  simp [rot]

theorem rot_fix {q a : G} : rot q a = a ↔ Commute a q := by
  rw [rot_apply, mul_assoc, inv_mul_eq_iff_eq_mul]
  rfl

theorem rot_iter (q a : G) (n : ℕ) :
    (rot q)^[n] a = rot (q ^ n) a := by
  induction n with
  | zero => simp [rot_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, rot_apply, rot_apply, rot_apply]
    group

theorem rot_four (q a : G) :
    rot q (rot q (rot q (rot q a))) = rot (q ^ 4) a :=
  rot_iter q a 4

theorem rotate {a b : G} (q : G) (h : Commute a b) :
    Commute (rot q a) (rot q b) := h.map (rot q)

theorem unrotate {a b q : G} (h : Commute (rot q a) (rot q b)) :
    Commute a b := by
  apply (rot q).injective
  rw [map_mul, map_mul, h.eq]

theorem commute_from_powers {s a : G} {m n : ℕ} (h : Nat.Coprime m n)
    (hm : Commute s (a ^ m)) (hn : Commute s (a ^ n)) : Commute s a := by
  have he : (a ^ m) ^ Nat.gcdA m n * (a ^ n) ^ Nat.gcdB m n = a := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
      ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one, zpow_one]
  exact he ▸ (hm.zpow_right (Nat.gcdA m n)).mul_right (hn.zpow_right (Nat.gcdB m n))

theorem commute_rot {s a q : G} (ha : Commute s a) (hq : Commute s q) :
    Commute s (rot q a) := by
  simpa only [rot_fix.mpr hq] using rotate q ha

/-- The sign only enters this argument through the Baumslag–Solitar relation. -/
def BS (a b : G) : Prop :=
  rot b (a ^ 488) = a ^ p ∨ rot b (a ^ 488) = (a ^ p)⁻¹

theorem BS.square {a b : G} (h : BS a b) :
    rot b (rot b (a ^ (488 * 488))) = a ^ (p * p) := by
  rw [pow_mul, map_pow]
  rcases h with h | h
  · rw [h, ← pow_mul, Nat.mul_comm p 488, pow_mul, map_pow, h, pow_mul]
  · rw [h, inv_pow, ← pow_mul, Nat.mul_comm p 488, pow_mul, map_inv, map_pow,
      h, inv_pow, inv_inv, pow_mul]

theorem BS.powers {a b s : G} (h : BS a b) :
    Commute s (rot b (a ^ 488)) ↔ Commute s (a ^ p) := by
  rcases h with h | h
  · rw [h]
  · rw [h, Commute.inv_right_iff]

theorem BS.shifts {a b d : G} (h : BS a b) (hd : Commute d (a ^ p)) :
    Commute (rot b d) (a ^ (p * p)) := by
  have ht := rotate b (hd.pow_right 488)
  rw [← pow_mul, Nat.mul_comm p 488, pow_mul, map_pow] at ht
  rcases h with h | h
  · rwa [h, ← pow_mul] at ht
  · rwa [h, inv_pow, ← pow_mul, Commute.inv_right_iff] at ht

/-- Conjugacy of the indicated powers forces `W*` to commute with `a`. -/
theorem central_word {a b d e : G} (h : BS a b)
    (hd : Commute d (a ^ p)) (he : Commute e (a ^ p))
    (hb : Commute (rot b d * e⁻¹) b) : Commute (rot b d * e⁻¹) a := by
  have hh := (he.pow_right p).inv_left
  rw [← pow_mul] at hh
  have hr := (h.shifts hd).mul_left hh
  refine commute_from_powers (m := p * p) (n := 488 * 488) (by decide) hr ?_
  apply unrotate (q := b)
  apply unrotate (q := b)
  rwa [h.square, rot_fix.mpr hb, rot_fix.mpr hb]


theorem BS.quartic {a b q : G} (h : BS a b) (hq : q = rot b (a ^ 122)) :
    q ^ 4 = a ^ p ∨ q ^ 4 = (a ^ p)⁻¹ := by
  rw [hq, ← map_pow, ← pow_mul]
  exact h

theorem BS.power_commutes {a b q : G} (h : BS a b) (hq : q = rot b (a ^ 122)) :
    Commute (a ^ p) q := by
  have ht := Commute.pow_self q 4
  rcases h.quartic hq with h | h
  · rwa [h] at ht
  · rwa [h, Commute.inv_left_iff] at ht

theorem BS.period {a b q : G} (h : BS a b) (hq : q = rot b (a ^ 122)) :
    rot q (rot q (rot q (rot q a))) = a := by
  rw [rot_four, rot_fix]
  rcases h.quartic hq with h | h
  · rw [h]; exact Commute.self_pow a p
  · rw [h]; exact (Commute.self_pow a p).inv_right

theorem displacement {a q d : G} (hd : d = a⁻¹ * rot q a)
    (h : Commute d q) (n : ℕ) : (rot q)^[n] a = a * d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_pow, rot_fix.mpr h, pow_succ']
    rw [← mul_assoc, show a * d = rot q a by rw [hd, mul_inv_cancel_left]]

/-- Consequences of the two relations used below.  In the last clause
commutation with `b` alone suffices since the other commutations are forced. -/
structure Pairs (a b q e : G) : Prop where
  ap : Commute (a ^ p) q
  period : rot q (rot q (rot q (rot q a))) = a
  cross : Commute a (rot q a)
  fixed : rot q e = e
  powerA : Commute (e ^ p) a
  powerB : Commute (e ^ p) b
  collapse : Commute e b → rot q a = a

/-- Lemma 6.5. -/
theorem pairs {a b q d e : G} (h : BS a b) (hq : q = rot b (a ^ 122))
    (hd : d = a⁻¹ * rot q a) (he : Commute e (a ^ p))
    (hb : Commute (rot b d * e⁻¹) b) : Pairs a b q e := by
  have hap := h.power_commutes hq
  have hdp : Commute d (a ^ p) := by
    rw [hd]
    exact (Commute.self_pow a p).inv_left.mul_left
      (commute_rot (Commute.pow_self a p) hap).symm
  let s := rot b d * e⁻¹
  have hs : s * e = rot b d := inv_mul_cancel_right _ _
  have hsa : Commute s a := central_word h hdp he hb
  have hsq : Commute s q := by rw [hq]; exact commute_rot (hsa.pow_right 122) hb
  have hda : Commute d a := by
    refine commute_from_powers (m := p) (n := 488) (by decide) hdp ?_
    apply unrotate (q := b)
    rw [h.powers, ← hs]
    exact (hsa.pow_right p).mul_left he
  have hqa : a * d = rot q a := by rw [hd, mul_inv_cancel_left]
  have hpow : d ^ p = 1 := by
    apply mul_left_cancel (a := a ^ p)
    rw [mul_one, ← hda.symm.mul_pow, hqa, ← map_pow, rot_fix.mpr hap]
  have hdbq : Commute (rot b d) q := by
    rw [hq]; exact rotate b (hda.pow_right 122)
  have hse : e = s⁻¹ * rot b d := by rw [← hs, inv_mul_cancel_left]
  have hfix := hsq.inv_left.mul_left hdbq
  rw [← hse] at hfix
  have hep : e ^ p = (s⁻¹) ^ p := by
    have hds : Commute s (rot b d) := by
      rw [hq] at hsq
      exact commute_rot ((by
        rw [hd]
        exact hsa.inv_right.mul_right (commute_rot hsa (by rwa [hq]))) : Commute s d) hb
    rw [hse, hds.inv_left.mul_pow, ← map_pow, hpow, map_one, mul_one]
  refine ⟨hap, h.period hq, ?_, rot_fix.mpr hfix, ?_, ?_, ?_⟩
  · rw [← hqa]; exact (Commute.refl a).mul_right hda.symm
  · rw [hep]; exact hsa.inv_left.pow_left p
  · rw [hep]; exact hb.inv_left.pow_left p
  · intro heb
    have hdb := hb.mul_left heb
    change Commute (s * e) b at hdb
    rw [hs, ← rot_fix] at hdb
    have hdq : Commute d q := by rwa [(rot b).injective hdb] at hdbq
    have h4 : d ^ 4 = 1 := by
      have hd4 := displacement hd hdq 4
      have hh : (rot q)^[4] a = a := h.period hq
      exact mul_left_cancel (a := a) (by rw [mul_one, ← hd4, hh])
    have h1 : d = 1 := by
      rw [show d = d ^ (122 * 4) * (d ^ p)⁻¹ by
        rw [show 122 * 4 = p + 1 by decide, pow_succ', mul_inv_cancel_right]]
      rw [pow_mul', h4, hpow, one_pow, inv_one, mul_one]
    rw [← hqa, h1, mul_one]

end MagicWord.StageIII
