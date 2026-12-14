import MagicWord.FourWords.Basic
import Mathlib.Tactic.FinCases

/-!
# The five blocks in $\mathbf Z/487$

Only the five initial values of the base function are used. The modular arithmetic
below is carried out on least nonnegative representatives, with explicit bounds
showing where addition agrees with addition in the natural numbers.
-/

namespace MagicWord.FourWords

abbrev Z := ZMod p

variable {A : Type} [Group A] (s₀ : A) (f₀ : Fin 4 → A)

/-- The element denoted $b$ in the proof, supported at the five block starts. -/
def patch (j : Z) : A :=
  if j = 0 then s₀
  else if j = 32 then f₀ 0
  else if j = 40 then f₀ 1
  else if j = 48 then f₀ 2
  else if j = 56 then f₀ 3
  else 1

def ell (j : Z) := (patch s₀ f₀ (j - 2))⁻¹ * patch s₀ f₀ j

def k (j : Z) := (ell s₀ f₀ (j - 1))⁻¹ * ell s₀ f₀ j

theorem k_zero : k s₀ f₀ 0 = s₀ := by
  change ((1 : A)⁻¹ * 1)⁻¹ * (1⁻¹ * s₀) = s₀
  simp

theorem k_r (i : Fin 4) : k s₀ f₀ (r i) = f₀ i := by
  fin_cases i <;> refine (show ((f₀ _)⁻¹ * 1)⁻¹ * (1⁻¹ * 1) = _ from ?_) <;> simp

private theorem patch_support {j : Z} (h : patch s₀ f₀ j ≠ 1) :
    j.val ≤ 56 ∧ (j.val = 0 ∨ 32 ≤ j.val) ∧ j.val % 8 = 0 := by
  unfold patch at h
  split at h
  · subst j; decide
  split at h
  · subst j; decide
  split at h
  · subst j; decide
  split at h
  · subst j; decide
  split at h
  · subst j; decide
  exact (h rfl).elim

private theorem ell_support {j : Z} (h : ell s₀ f₀ j ≠ 1) :
    j.val ≤ 58 ∧ (j.val ≤ 2 ∨ 32 ≤ j.val) ∧ (j.val % 8 = 0 ∨ j.val % 8 = 2) := by
  by_cases e : patch s₀ f₀ j = 1
  · have e' : patch s₀ f₀ (j - 2) ≠ 1 := by
      intro t
      simp [ell, e, t] at h
    have h' := patch_support s₀ f₀ e'
    have hv : (2 : Z).val = 2 := by decide
    have ht := ZMod.val_add_of_lt (a := j - 2) (b := 2) (by unfold p; omega)
    rw [sub_add_cancel] at ht
    omega
  · have := patch_support s₀ f₀ e
    omega

theorem ell_separated (j : Z) : ell s₀ f₀ (j - 1) = 1 ∨ ell s₀ f₀ j = 1 := by
  by_contra! h
  have h₀ := ell_support s₀ f₀ h.1
  have h₁ := ell_support s₀ f₀ h.2
  have hv : (1 : Z).val = 1 := by decide
  have ht := ZMod.val_add_of_lt (a := j - 1) (b := 1) (by unfold p; omega)
  rw [sub_add_cancel] at ht
  omega

/-- The union of the five intervals of length four. -/
def D (j : Z) : Prop :=
  j.val ≤ 59 ∧ (j.val ≤ 3 ∨ 32 ≤ j.val) ∧ j.val % 8 ≤ 3

theorem k_support {j : Z} (h : k s₀ f₀ j ≠ 1) : D j := by
  unfold D
  by_cases e : ell s₀ f₀ j = 1
  · have e' : ell s₀ f₀ (j - 1) ≠ 1 := by
      intro t
      simp [k, e, t] at h
    have h' := ell_support s₀ f₀ e'
    have hv : (1 : Z).val = 1 := by decide
    have ht := ZMod.val_add_of_lt (a := j - 1) (b := 1) (by unfold p; omega)
    rw [sub_add_cancel] at ht
    omega
  · have := ell_support s₀ f₀ e
    omega

theorem unique_overlap {j : Z} (i : Fin 4) (h₀ : D j) (h₁ : D (j - r i)) :
    j = (r i : Z) := by
  unfold D at *
  have hr : (r i : Z).val = 35 + 8 * i.val :=
    ZMod.val_natCast_of_lt (by unfold r p; omega)
  have ht := ZMod.val_add_of_lt (a := j - (r i : Z)) (b := (r i : Z)) (by unfold p; omega)
  rw [sub_add_cancel] at ht
  apply ZMod.val_injective
  omega

theorem disjoint_overlap {j : Z} (i : Fin 4) (h₀ : D j) (h₁ : D (j - 2 * r i)) :
    False := by
  unfold D at *
  have hr : ((2 : Z) * r i).val = 2 * (35 + 8 * i.val) := by
    rw [← Nat.cast_two, ← Nat.cast_mul]
    exact ZMod.val_natCast_of_lt (by unfold r p; omega)
  have ht := ZMod.val_add_of_lt (a := j - 2 * (r i : Z)) (b := 2 * (r i : Z)) (by unfold p; omega)
  rw [sub_add_cancel] at ht
  omega

end MagicWord.FourWords
