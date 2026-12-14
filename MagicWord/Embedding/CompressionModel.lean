import MagicWord.Embedding.CompressionCore
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Nat

/-!
# A faithful model for the compressed presentation

First take three disjoint countably infinite sets A, B, C. A group acting
faithfully over A has a commuting copy over B, and its diagonal action over
A ∪ B is conjugate to its original action. For the second step place this
whole construction over the zero fibre of the affine line modulo q.
-/
namespace MagicWord.Embedding.Compression

open Equiv

variable {G X J : Type} [Group G]

/-- Apply a permutation of X in the fibres selected by p. -/
private def mask (X : Type) (p : J → Bool) : Perm X →* Perm (J × X) where
  toFun a :=
    { toFun := fun z => (z.1, if p z.1 then a z.2 else z.2)
      invFun := fun z => (z.1, if p z.1 then a.symm z.2 else z.2)
      left_inv := by rintro ⟨i,x⟩; cases h : p i <;> simp [h]
      right_inv := by rintro ⟨i,x⟩; cases h : p i <;> simp [h] }
  map_one' := by apply Perm.ext; rintro ⟨i,x⟩; simp
  map_mul' a b := by apply Perm.ext; rintro ⟨i,x⟩; cases h : p i <;> simp [h]

private lemma mask_injective (p : J → Bool) (i : J) (hi : p i = true) :
    Function.Injective (mask X p) := by
  intro a b h
  apply Perm.ext
  intro x
  have e := congrArg (fun f : Perm (J × X) => (f (i,x)).2) h
  simpa [mask, hi] using e

private def move (X : Type) (f : Perm J) : Perm (J × X) :=
  f.prodCongr (Equiv.refl X)

private theorem conjugate_mask (p : J → Bool) (a : Perm X) (f : Perm J) :
    cj (mask X p a) (move X f) = mask X (p ∘ f) a := by
  rw [cj, mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Perm.ext
  rintro ⟨i,x⟩
  rfl

private def regular (G : Type) [Group G] : G →* Perm G where
  toFun := Equiv.mulLeft
  map_one' := by apply Perm.ext; intro x; exact one_mul x
  map_mul' a b := by apply Perm.ext; intro x; exact mul_assoc a b x

private theorem regular_injective : Function.Injective (regular G) := by
  intro a b h
  have e : a * 1 = b * 1 := congrArg (fun f : Perm G => f 1) h
  simpa using e

private abbrev Slots := (ℕ ⊕ ℕ) ⊕ ℕ

private def first : Slots → Bool
  | .inl (.inl _) => true
  | _ => false

private def swapAB : Perm Slots := (Equiv.sumComm ℕ ℕ).sumCongr (Equiv.refl ℕ)

/-- The inverse image of A is A ∪ B. -/
private def enlarge : Perm Slots :=
  (Equiv.natSumNatEquivNat.sumCongr Equiv.natSumNatEquivNat.symm).trans
    (Equiv.sumAssoc ℕ ℕ ℕ).symm

private theorem mitosis (G : Type) [Group G] :
    ∃ (ι : G →* Perm (Slots × G)) (u v : Perm (Slots × G)),
      Function.Injective ι ∧ (∀ a b, Commute (ι a) (cj (ι b) u)) ∧
        ∀ a, cj (ι a) v = ι a * cj (ι a) u := by
  refine ⟨(mask G first).comp (regular G), move G swapAB, move G enlarge,
    (mask_injective first (.inl (.inl 0)) rfl).comp regular_injective, ?_, ?_⟩
  · intro a b
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, conjugate_mask]
    apply Perm.ext
    rintro ⟨((i | i) | i), x⟩ <;> rfl
  · intro a
    rw [MonoidHom.comp_apply, conjugate_mask, conjugate_mask]
    apply Perm.ext
    rintro ⟨((i | i) | i), x⟩
    · rfl
    · rfl
    · have h : first (enlarge (.inr i)) = false := by
        change first ((Equiv.sumAssoc ℕ ℕ ℕ).symm
          (.inr (Equiv.natSumNatEquivNat.symm i))) = false
        cases Equiv.natSumNatEquivNat.symm i <;> rfl
      change (Sum.inr i, if first (enlarge (.inr i)) then a*x else x) =
        ((Sum.inr i : Slots), x)
      rw [h]; rfl

private def zeroFibre (m : ℕ) (i : ZMod m) : Bool := decide (i = 0)

private def shift (m : ℕ) (X : Type) := move X (Equiv.addRight (1 : ZMod m))

private def scale {m d : ℕ} (hd : d.Coprime m) (X : Type) :=
  move X (ZMod.unitOfCoprime d hd).mulLeft.symm

private theorem shift_pow (m k : ℕ) (i : ZMod m) (x : X) :
    (shift m X ^ k) (i,x) = (i + k,x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    change (i + k + 1,x) = _
    rw [Nat.cast_succ, add_assoc]

private theorem shift_period (m : ℕ) (X : Type) : shift m X ^ m = 1 := by
  apply Perm.ext
  rintro ⟨i,x⟩
  rw [shift_pow, ZMod.natCast_self, add_zero]
  rfl

private theorem scale_shift {m d : ℕ} (hd : d.Coprime m) (X : Type) :
    cj (shift m X) (scale hd X) = shift m X ^ d := by
  apply Perm.ext
  rintro ⟨i,x⟩
  rw [shift_pow]
  let f := (ZMod.unitOfCoprime d hd).mulLeft
  change (f (f.symm i + 1),x) = (i + d,x)
  have h (j : ZMod m) : f j = d * j := by simp [f, Units.mulLeft_apply]
  rw [h, mul_add, mul_one, ← h, Equiv.apply_symm_apply]

private theorem scale_central {m d : ℕ} (hd : d.Coprime m) (a : Perm X) :
    Commute (mask X (zeroFibre m) a) (scale hd X) := by
  let f := (ZMod.unitOfCoprime d hd).mulLeft
  have h0 : f 0 = 0 := by simp [f, Units.mulLeft_apply]
  have h : zeroFibre m ∘ f.symm = zeroFibre m := by
    funext i
    simp [zeroFibre, Equiv.symm_apply_eq, h0]
  have e := conjugate_mask (zeroFibre m) a f.symm
  rw [h, cj, mul_assoc, inv_mul_eq_iff_eq_mul] at e
  exact e

private theorem shift_disjoint (m : ℕ) [NeZero m] [Nontrivial (ZMod m)] (a b : Perm X) :
    Commute (cj (mask X (zeroFibre m) a) (shift m X)) (mask X (zeroFibre m) b) := by
  rw [shift, conjugate_mask]
  apply Perm.ext
  rintro ⟨i,x⟩
  by_cases e : i = 0
  · subst i
    simp [mask, zeroFibre]
  · simp [mask, zeroFibre, e]

private lemma pack_one {R : List (F Two)} (a b t : G)
    (h : ∀ r ∈ R, ev a b r = 1) : pack R a b t = 1 := by
  apply List.prod_eq_one
  intro z hz
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  rw [h _ (List.get_mem R i)]
  simp [cj]

/-- Any model of the input extends, in an overgroup, to a model of all
seventeen relations. -/
theorem realise {R : List (F Two)} {m d : ℕ} (hm : m.Prime) (hd : m.Coprime d)
    (a b : G) (h : ∀ r ∈ R, ev a b r = 1) :
    ∃ (ι : G →* Perm (ZMod m × Slots × G)) (u v t s : Perm (ZMod m × Slots × G)),
      Function.Injective ι ∧ constraints R m d (ι a) (ι b) u v t s := by
  letI : Fact m.Prime := ⟨hm⟩
  obtain ⟨j,u,v,hj,hu,hv⟩ := mitosis G
  let k := mask (Slots × G) (zeroFibre m)
  have hk : Function.Injective k := mask_injective _ 0 (by simp [zeroFibre])
  have cross (x y : G) : Commute (k (j x)) (cj (k (j y)) (k u)) := by
    rw [← map_cj]
    exact (hu x y).map k
  have diag (x : G) : cj (k (j x)) (k v) = k (j x) * cj (k (j x)) (k u) := by
    rw [← map_cj, hv, map_mul, map_cj]
  refine ⟨k.comp j, k u, k v, shift m _, scale hd.symm _, hk.comp hj,
    shift_period _ _, scale_shift _ _, scale_central _ _, scale_central _ _,
    scale_central _ _, scale_central _ _, shift_disjoint _ _ _, shift_disjoint _ _ _,
    shift_disjoint _ _ _, shift_disjoint _ _ _, cross a a, cross a b,
    cross b a, cross b b, diag a, diag b, pack_one _ _ _ ?_⟩
  intro r hr
  rw [← map_ev, h _ hr, map_one]

end MagicWord.Embedding.Compression
