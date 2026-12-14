import MagicWord.StageII.Affine
import MagicWord.Universal

/-!
# The action of J₀ on the first parser

We use Mathlib's left action convention for semidirect products. Thus the
left action by t subtracts one from the index, and the left action by s
doubles it. Their inverses give exactly the paper's right conjugations.
-/

namespace MagicWord.StageII
open Affine StageI

def z (W : F I) (i : I) := q1 W (FreeGroup.of i)

theorem z_ext {W : F I} {G : Type} [Group G] {f g : G1 W →* G}
    (h : ∀ i, f (z W i) = g (z W i)) : f = g := by
  have e : f.comp (q1 W) = g.comp (q1 W) := FreeGroup.ext_hom _ _ h
  apply MonoidHom.ext
  intro a
  obtain ⟨V, rfl⟩ := q1_surjective W a
  exact DFunLike.congr_fun e V

theorem central (W : F I) (k : G1 W) : Commute (q1 W W) k := by
  obtain ⟨V, rfl⟩ := q1_surjective W k
  induction V using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Commute.one_right _
  | of i => simpa only [lift_self, Function.comp_apply] using (rel1_q1 W).central i
  | inv_of _ h => rw [map_inv]; exact h.inv_right
  | mul _ _ h k => rw [map_mul]; exact h.mul_right k

def atIndex (u : J₀) (i : I) := coeff (p ^ 2) u.time * i - u.offset

private theorem generate (n m : ℕ) :
    Gamma (FreeGroup.lift (fun i : I => FreeGroup.of (g ^ n * i + (m : I)))) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    induction n with
    | zero =>
      rw [show FreeGroup.lift (fun i : I => FreeGroup.of (g ^ 0 * i)) = MonoidHom.id _
        by ext; simp]
      exact .id
    | succ n h =>
      rw [show FreeGroup.lift (fun i : I => FreeGroup.of (g ^ (n+1) * i)) =
          scale.comp (FreeGroup.lift fun i : I => FreeGroup.of (g ^ n * i)) by
        ext; simp [scale, pow_succ', mul_assoc]]
      exact .scale h
  | succ m h =>
    rw [show FreeGroup.lift (fun i : I => FreeGroup.of (g ^ n * i + ((m+1 : ℕ) : I))) =
        shift.comp (FreeGroup.lift fun i : I => FreeGroup.of (g ^ n * i + (m : I))) by
      ext; simp [shift, add_assoc]]
    exact .shift h

theorem affine_gamma (u : J₀) :
    Gamma (FreeGroup.lift (fun i : I => FreeGroup.of (atIndex u i))) := by
  have h : g ^ (period - 1) = 2 := by
    calc
      _ = (2 * g) * g ^ (period - 1) := by rw [twice_g, one_mul]
      _ = _ := by rw [mul_assoc, ← pow_succ', show period - 1 + 1 = period by rfl, g_period, mul_one]
  simpa only [pow_mul, h, ZMod.natCast_zmod_val, atIndex, coeff, sub_eq_add_neg] using
    generate ((period - 1) * u.time.val) (-u.offset).val

theorem q_fixed {W : F I} {f} (hf : Gamma f) : q1 W (f W) = q1 W W := by
  simpa only [lift_self] using (rel1_q1 W).fixed f hf

private theorem rel_shifted (W : F I) (u : J₀) : Rel1 W (z W ∘ atIndex u) := by
  let e := FreeGroup.lift (fun i : I => FreeGroup.of (atIndex u i))
  have he : FreeGroup.lift (z W ∘ atIndex u) = (q1 W).comp e := by
    ext i
    simp [e, z]
  have hg : Gamma e := affine_gamma u
  constructor
  · rw [he, MonoidHom.comp_apply, q_fixed hg]
    simpa only [lift_self] using (rel1_q1 W).pow
  · intro i
    rw [he, MonoidHom.comp_apply, q_fixed hg]
    exact central W _
  · intro f hf
    rw [he, MonoidHom.comp_apply, MonoidHom.comp_apply, q_fixed hg]
    exact q_fixed (W := W) (Gamma.comp hg hf)

def act (W : F I) (u : J₀) : G1 W →* G1 W := (rel_shifted W u).lift

@[simp] theorem act_z (W : F I) (u : J₀) (i : I) :
    act W u (z W i) = z W (atIndex u i) := by
  unfold act z
  rw [Rel1.lift_q1, FreeGroup.lift_apply_of]
  rfl

theorem act_mul (W : F I) (u v : J₀) : act W (u * v) = (act W u).comp (act W v) := by
  apply z_ext
  intro i
  simp only [MonoidHom.comp_apply, act_z, atIndex, mul_offset, mul_time, coeff_add]
  congr 1
  rw [mul_assoc, mul_sub, sub_add_eq_sub_sub, sub_right_comm]

theorem act_one (W : F I) : act W 1 = MonoidHom.id _ := by
  apply z_ext
  intro i
  simp [atIndex]

def action (W : F I) : J₀ →* MulAut (G1 W) where
  toFun u := {
    toFun := act W u
    invFun := act W u⁻¹
    left_inv := fun k => by rw [← MonoidHom.comp_apply, ← act_mul, inv_mul_cancel, act_one]; rfl
    right_inv := fun k => by rw [← MonoidHom.comp_apply, ← act_mul, mul_inv_cancel, act_one]; rfl
    map_mul' := map_mul _ }
  map_one' := by ext k; exact DFunLike.congr_fun (act_one W) k
  map_mul' u v := by ext k; exact DFunLike.congr_fun (act_mul W u v) k

theorem action_fix (W : F I) (u : J₀) : action W u (q1 W W) = q1 W W := by
  change act W u (q1 W W) = _
  rw [act, Rel1.lift_q1]
  have he : FreeGroup.lift (z W ∘ atIndex u) =
      (q1 W).comp (FreeGroup.lift (fun i : I => FreeGroup.of (atIndex u i))) := by
    ext i; simp [z]
  rw [he, MonoidHom.comp_apply, q_fixed (affine_gamma u)]

theorem action_t (W : F I) (i : I) (n : ℕ) :
    action W (t (p ^ 2) ^ n) (z W (i + n)) = z W i := by
  change act W (t (p ^ 2) ^ n) (z W (i + n)) = _
  rw [act_z, t_pow]
  simp [atIndex]

theorem action_s (W : F I) : action W (s (p ^ 2)) (z W 0) = z W 0 := by
  change act W (s (p ^ 2)) (z W 0) = _
  rw [act_z]
  simp [atIndex, s]

def f : J₀ := (s (p ^ 2) ^ period) ^ 2

theorem f_time : coeff (p ^ 2) f.time = 1 ∧ f.offset = 0 := by
  rw [f, ← pow_mul, s_pow]
  exact ⟨by dsimp; rw [coeff_nat, pow_mul, two_period, one_pow], rfl⟩

theorem f_central (u : J₀) : Commute f u := by
  show f * u = u * f
  ext <;> simp [f_time.1, f_time.2, add_comm]

theorem action_f (W : F I) : action W f = 1 := by
  have he : act W f = MonoidHom.id _ := by
    apply z_ext
    intro i
    simp [atIndex, f_time.1, f_time.2]
  ext k
  exact DFunLike.congr_fun he k

end MagicWord.StageII
