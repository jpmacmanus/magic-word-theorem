import MagicWord.FourWords.Blocks
import MagicWord.FourWords.Wreath

/-!
# The two shifts and the four evaluations of $V_i$

We embed $H$ by two successive diagonal maps. The computing elements $u$ and $v$
are shifts of lengths one and two, the second conjugated by the base function
defined on the five block starts. The support lemmas from `Blocks` keep the
calculations valid without any assumption on $H$.
-/

namespace MagicWord.FourWords

open RegularWreathProduct Multiplicative

variable {H : Type} [Group H]

abbrev Real (H : Type) [Group H] := Wreath (J H) Z

def inc : H →* Real H := (diag Z).comp (diag ℤ)

theorem inc_injective : Function.Injective (inc : H →* Real H) :=
  diag_injective.comp diag_injective

theorem inc_center {g : H} (hg : g ∈ Subgroup.center H) :
    inc g ∈ Subgroup.center (Real H) := diag_center (diag_center hg)

def u (H : Type) [Group H] : Real H := shift (J H) (1 : Z)

variable (h : Fin 4 → H)

/-- The conjugate of the double shift. -/
def v : Real H := cj (u H ^ 2) (base (patch (s H) (f ∘ h)))

theorem u_pow (n : ℕ) : (u H) ^ n = shift (J H) (n : Z) := by
  rw [u, shift_pow, nsmul_eq_mul, mul_one]

theorem u_period : (u H) ^ p = 1 := by rw [u_pow, ZMod.natCast_self, shift_zero]

theorem cj_power {G : Type} [Group G] (x y : G) (n : ℕ) :
    cj x y ^ n = cj (x ^ n) y := by
  simpa only [cj, inv_inv] using (conj_pow (a := y⁻¹) (b := x) (i := n))

theorem v_period : (v h) ^ p = 1 := by
  unfold v
  rw [cj_power, ← pow_mul, Nat.mul_comm, pow_mul, u_period, one_pow]
  simp [cj]

theorem v_eq : v h = (u H) ^ 2 * base (ell (s H) (f ∘ h)) := by
  let b := base (patch (s H) (f ∘ h))
  have hv : v h = u H ^ 2 * ((cj b (u H ^ 2))⁻¹ * b) := by
    change cj (u H ^ 2) b = _
    unfold cj
    group
  rw [hv, u_pow, Nat.cast_two]
  unfold b
  rw [cj_shift, ← map_inv, ← map_mul]
  rfl

theorem br_uv : br (u H) (v h) = base (k (s H) (f ∘ h)) := by
  let l := base (ell (s H) (f ∘ h))
  rw [v_eq, show br (u H) (u H ^ 2 * l) = (cj l (u H))⁻¹ * l by
      unfold cj br; group]
  unfold l u
  rw [cj_shift, ← map_inv, ← map_mul]
  rfl

private theorem k_comm : Commute (base (k (s H) (f ∘ h))) (base (ell (s H) (f ∘ h))) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  funext j
  simp only [Pi.mul_apply, k]
  rcases ell_separated (s H) (f ∘ h) j with he | he <;> simp [he]

theorem br_inv_uv : br (u H)⁻¹ (v h)⁻¹ =
    base (fun j => k (s H) (f ∘ h) (j + 3)) := by
  rw [show br (u H)⁻¹ (v h)⁻¹ = (u H * v h) * br (u H) (v h) * (u H * v h)⁻¹ by
      unfold br; group, br_uv]
  let l := base (ell (s H) (f ∘ h))
  let d := base (k (s H) (f ∘ h))
  have e : u H * v h = u H ^ 3 * l := by rw [v_eq]; unfold l; group
  rw [e, show (u H ^ 3 * l) * d * (u H ^ 3 * l)⁻¹ = cj d (u H ^ 3)⁻¹ by
      rw [mul_assoc (u H ^ 3) l d, (show l * d = d * l from (k_comm h).symm.eq)]
      unfold cj
      group]
  unfold d
  rw [u_pow, shift_inv, cj_shift]
  simp

private theorem V_base {G : Type} [Group G] (i : Fin 4) (x y : Wreath G Z) (d : Z → G)
    (hd : br x y = base d) :
    V i x y = base (fun j =>
      let w := x ^ r i
      let g := cj (d (w.right.toAdd + j)) (w.left (w.right * ofAdd j))
      br (br (d j) g) g) := by
  simp only [V, hd, cj_base, br_base]

private theorem V_shift {G : Type} [Group G] (i : Fin 4) (x y : Wreath G Z) (d : Z → G)
    (hd : br x y = base d) (t : Z) (ht : x ^ r i = shift G t) :
    V i x y = base (fun j => br (br (d j) (d (j - t))) (d (j - t))) := by
  simp only [V, hd, ht, cj_shift, br_base]

theorem V_uv (i : Fin 4) : V i (u H) (v h) =
    base (fun j : Z => if j = (r i : Z) then diag ℤ (h i) else 1) := by
  rw [V_shift i _ _ _ (br_uv h) _ (u_pow (r i))]
  congr 1
  funext j
  split
  · subst j
    rw [sub_self, k_zero, k_r]
    exact forward (h i)
  · rename_i ne
    by_cases e : k (s H) (f ∘ h) j = 1
    · simp [e, br]
    by_cases e' : k (s H) (f ∘ h) (j - (r i : Z)) = 1
    · simp [e', br]
    exact (ne (unique_overlap i (k_support _ _ e) (k_support _ _ e'))).elim

theorem V_inv_uv (i : Fin 4) : V i (u H)⁻¹ (v h)⁻¹ = 1 := by
  have hu : (u H)⁻¹ ^ r i = shift (J H) (-(r i : Z)) := by rw [inv_pow, u_pow, shift_inv]
  rw [V_shift i _ _ _ (br_inv_uv h) _ hu]
  refine (congrArg base (show _ = (1 : Z → J H) from ?_)).trans (map_one base)
  funext j
  simp only [Pi.one_apply, sub_neg_eq_add, add_right_comm j (r i : Z) 3]
  by_cases e : k (s H) (f ∘ h) (j + 3) = 1
  · simp [e, br]
  by_cases e' : k (s H) (f ∘ h) (j + 3 + (r i : Z)) = 1
  · simp [e', br]
  have eq := unique_overlap i (k_support _ _ e') (by rw [add_sub_cancel_right]; exact k_support _ _ e)
  have ez : j + 3 = 0 := add_right_cancel (eq.trans (zero_add _).symm)
  rw [eq, ez, k_zero, k_r]
  exact reverse (h i)

/-- With the arguments swapped the two supports are disjoint, since the
relative shift is now twice the original one. Inversion translates both
supports and negates the relative shift. -/
private theorem swapped (i : Fin 4) (x y : Real H) (d : Z → J H) (t : Z)
    (hd : br y x = base d) (hs : ∀ j, d j ≠ 1 → D (j + t))
    (hx : x.right.toAdd = -2 ∨ x.right.toAdd = 2) : V i x y = 1 := by
  have e : br x y = base d⁻¹ := by
    rw [map_inv, ← hd]
    unfold br
    group
  rw [V_base i _ _ _ e]
  refine (congrArg base (show _ = (1 : Z → J H) from ?_)).trans (map_one base)
  funext j
  let w := (x ^ r i).right.toAdd
  have hw : w = -(2 * (r i : Z)) ∨ w = 2 * (r i : Z) := by
    unfold w
    rw [show (x ^ r i).right = x.right ^ r i from map_pow rightHom x (r i),
      toAdd_pow, nsmul_eq_mul]
    rcases hx with he | he <;> simp [he, mul_comm]
  by_cases e₀ : d j = 1
  · simp [e₀, br]
  by_cases e₁ : d (w + j) = 1
  · unfold w at e₁
    simp [e₁, cj, br]
  have h₀ := hs j e₀
  have h₁ := hs (w + j) e₁
  exfalso
  rcases hw with hw | hw
  · apply disjoint_overlap i h₀
    rwa [show j + t - 2 * (r i : Z) = w + j + t by rw [hw]; ring]
  · apply disjoint_overlap i h₁
    rwa [show w + j + t - 2 * (r i : Z) = j + t by rw [hw]; ring]

theorem v_right : (v h).right.toAdd = -2 := by
  rw [v_eq, u_pow]
  simp [shift, base]

theorem V_vu (i : Fin 4) : V i (v h) (u H) = 1 :=
  swapped i _ _ _ 0 (br_uv h)
    (fun _ he => by simpa using k_support _ _ he) (Or.inl (v_right h))

theorem V_inv_vu (i : Fin 4) : V i (v h)⁻¹ (u H)⁻¹ = 1 :=
  swapped i _ _ _ 3 (br_inv_uv h)
    (fun _ he => k_support _ _ he) (Or.inr (by rw [inv_right, toAdd_inv, v_right, neg_neg]))

end MagicWord.FourWords
