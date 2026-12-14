import Mathlib.GroupTheory.Perm.Basic

/-!
# A permutation model for the two-generator embedding

We give a direct proof of the two-generator embedding used in §4.1,
preserving the number of defining relations. The chosen words are
commutators, which also gives the derived subgroup condition in §6.

For an arbitrary sequence `g i` in a group `G`, we realise every `g i`
simultaneously by the same two permutations `a` and `b` using the words
`[b^(a^(2i+1)), b]`. All commutators here are in the convention of §2.1.
-/

namespace MagicWord.Embedding.TwoGenerators

open Equiv

variable {G X : Type*} [Group G]

/-- Translation of the height coordinate. -/
def shift (X : Type*) : Perm (ℤ × X) where
  toFun q := (q.1 + 1, q.2)
  invFun q := (q.1 - 1, q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- On each fibre `j`, apply just the permutation `f j`. -/
private def fibre (X : Type*) : (ℤ → Perm X) →* Perm (ℤ × X) where
  toFun f :=
    { toFun := fun q => (q.1, f q.1 q.2)
      invFun := fun q => (q.1, (f q.1)⁻¹ q.2)
      left_inv := by intro q; simp
      right_inv := by intro q; simp }
  map_one' := by ext q <;> rfl
  map_mul' f g := by ext q <;> rfl

private theorem shift_pow (n : ℕ) (k : ℤ) (x : X) :
    (shift X ^ n) (k, x) = (k + (n : ℤ), x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    change (k + (n : ℤ) + 1, x) = _
    simp [Int.add_assoc]

private theorem shift_fibre (f : ℤ → Perm X) (n : ℕ) :
    (shift X ^ n)⁻¹ * fibre X f * shift X ^ n =
      fibre X (fun k => f (k + (n : ℤ))) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Equiv.ext
  rintro ⟨k, x⟩
  rw [Perm.mul_apply, Perm.mul_apply, shift_pow]
  exact (shift_pow n k (f (k + (n : ℤ)) x)).symm

/-- The left regular action on the second coordinate. -/
def regular (G : Type*) [Group G] : G →* Perm (ℤ × G) where
  toFun g :=
    { toFun := fun q => (q.1, g * q.2)
      invFun := fun q => (q.1, g⁻¹ * q.2)
      left_inv := by intro q; simp
      right_inv := by intro q; simp }
  map_one' := by apply Equiv.ext; intro q; simp
  map_mul' g h := by apply Equiv.ext; intro q; simp [mul_assoc]

theorem regular_injective : Function.Injective (regular G) := by
  intro g h e
  have h' : g * 1 = h * 1 := congrArg (fun f : Perm (ℤ × G) => (f (0, 1)).2) e
  simpa using h'

/-- At height `j`, multiply on the left by `g ^ j`. -/
def ramp (g : G) : Perm (ℤ × G) where
  toFun q := (q.1, g ^ q.1 * q.2)
  invFun q := (q.1, (g ^ q.1)⁻¹ * q.2)
  left_inv q := by simp
  right_inv q := by simp

theorem ramp_shift (g : G) :
    (ramp g)⁻¹ * (shift G)⁻¹ * ramp g * shift G = regular G g := by
  rw [mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]
  apply Equiv.ext
  rintro ⟨j, x⟩
  change (j + 1, g ^ (j + 1) * x) = (j + 1, g ^ j * (g * x))
  rw [zpow_add, zpow_one, mul_assoc]

/-- Put the regular action on the zeroth fibre only. -/
private def copy (G : Type*) [Group G] : G →* (ℤ → Perm (ℤ × G)) where
  toFun g k := if k = 0 then regular G g else 1
  map_one' := by funext k; simp
  map_mul' _ _ := by funext k; by_cases h : k = 0 <;> simp [h]

/-- The second generator. Its nontrivial fibres can only occur at zero
and at the positive odd integers. -/
private def columns (g : ℕ → G) (k : ℤ) : Perm (ℤ × G) :=
  if k = 0 then shift G else
    if 0 < k ∧ k % 2 = 1 then ramp (g (k.toNat / 2)) else 1

private theorem column_commutator (g : ℕ → G) (i : ℕ) (k : ℤ) :
    let x := columns g (k + ((2 * i + 1 : ℕ) : ℤ))
    let y := columns g k
    x⁻¹ * y⁻¹ * x * y = copy G (g i) k := by
  dsimp only
  by_cases hk : k = 0
  · subst k
    have h : columns g ((2 * i + 1 : ℕ) : ℤ) = ramp (g i) := by
      unfold columns
      rw [if_neg (by omega), if_pos (by omega)]
      congr 2
      omega
    rw [Int.zero_add, h]
    exact ramp_shift (g i)
  · have h0 : copy G (g i) k = 1 := if_neg hk
    rw [h0]
    by_cases ho : 0 < k ∧ k % 2 = 1
    · have h : columns g (k + ((2 * i + 1 : ℕ) : ℤ)) = 1 := by
        unfold columns
        rw [if_neg (by omega), if_neg (by omega)]
      rw [h]
      simp
    · have h : columns g k = 1 := by simp [columns, hk, ho]
      simp [h]

/-- A single pair in a single overgroup works simultaneously for
all entries of an arbitrary sequence. -/
theorem realise (g : ℕ → G) :
    ∃ (ι : G →* Perm (ℤ × ℤ × G)) (a b : Perm (ℤ × ℤ × G)),
      Function.Injective ι ∧ ∀ i : ℕ,
        let c := (a ^ (2 * i + 1))⁻¹ * b * a ^ (2 * i + 1)
        c⁻¹ * b⁻¹ * c * b = ι (g i) := by
  refine ⟨(fibre _).comp (copy G), shift _, fibre _ (columns g), ?_, ?_⟩
  · intro g h e
    apply regular_injective
    apply Equiv.ext
    intro x
    exact congrArg (fun f : Perm (ℤ × ℤ × G) => (f (0, x)).2) e
  · intro i
    dsimp only
    rw [shift_fibre, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
      MonoidHom.comp_apply]
    exact congrArg (fibre _) (funext (column_commutator g i))

end MagicWord.Embedding.TwoGenerators
