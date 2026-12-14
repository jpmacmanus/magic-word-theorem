import MagicWord.StageIII.Construction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.HNNExtension

/-!
# The central product in Proposition 6.4(2)

We may amalgamate the whole subgroup of central elements fixed by the swap.
This contains the two specified central elements. The quotient embeds in its
permutation group by left translation, allowing a quarter turn to be represented
in the same group.
-/

namespace MagicWord.StageIII
variable {K : Type} [Group K]

namespace Product
variable (θ : K →* K)

/-- The subgroup identified with the identity in the central product. -/
def diagonal : Subgroup (K × K) where
  carrier := {r | (∀ x, Commute r.1 x) ∧ θ r.1 = r.1 ∧ r.2 = r.1⁻¹}
  one_mem' := ⟨fun _ => Commute.one_left _, map_one _, (inv_one).symm⟩
  mul_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,ta,(hb : b = a⁻¹)⟩ ⟨hc,tc,(hd : d = c⁻¹)⟩
    refine ⟨fun i => (ha i).mul_left (hc i), ?_, ?_⟩
    · change θ (a * c) = a * c
      rw [map_mul, ta, tc]
    · change b * d = (a * c)⁻¹
      rw [hb, hd, mul_inv_rev]
      exact (ha c).inv_inv.eq
  inv_mem' := by
    rintro ⟨a,b⟩ ⟨ha,ta,(hb : b = a⁻¹)⟩
    exact ⟨fun i => (ha i).inv_left, (map_inv θ a).trans (congrArg Inv.inv ta),
      congrArg Inv.inv hb⟩

instance : (diagonal θ).Normal where
  conj_mem := by
    rintro ⟨a,b⟩ h ⟨x,y⟩
    have ha : ∀ x, Commute a x := h.1
    have hb : b = a⁻¹ := h.2.2
    have hc : Commute b y := by rw [hb]; exact (ha y).inv_left
    have hh : (x,y) * (a,b) * (x,y)⁻¹ = (a,b) := by
      change (x * a * x⁻¹, y * b * y⁻¹) = (a,b)
      rw [(ha x).symm.eq, hc.symm.eq, mul_inv_cancel_right, mul_inv_cancel_right]
    rwa [hh]

abbrev Space := (K × K) ⧸ diagonal θ
abbrev P := Equiv.Perm (Space θ)

def pair : K × K →* P θ :=
  (MulAction.toPermHom (Space θ) (Space θ)).comp (QuotientGroup.mk' (diagonal θ))

def L : K →* P θ := (pair θ).comp (MonoidHom.inl K K)
def R : K →* P θ := (pair θ).comp (MonoidHom.inr K K)

theorem LR (g h : K) : L θ g * R θ h = pair θ (g,h) := by
  change pair θ (g,1) * pair θ (1,h) = _
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

theorem commute (g h : K) : Commute (L θ g) (R θ h) := by
  change pair θ (g,1) * pair θ (1,h) = pair θ (1,h) * pair θ (g,1)
  rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, one_mul, mul_one]

theorem pair_one (g h : K) : pair θ (g,h) = 1 ↔
    (∀ x, Commute g x) ∧ θ g = g ∧ h = g⁻¹ := by
  change _ ↔ (g,h) ∈ diagonal θ
  rw [← QuotientGroup.eq_one_iff]
  constructor
  · intro hh
    have he := DFunLike.congr_fun hh (1 : Space θ)
    change (QuotientGroup.mk (g,h) : Space θ) * 1 = 1 at he
    rwa [mul_one] at he
  · intro hh
    exact (congrArg (MulAction.toPermHom (Space θ) (Space θ)) hh).trans (map_one _)

theorem L_injective : Function.Injective (L θ) := by
  intro g h he
  rw [← mul_inv_eq_one] at he ⊢
  rw [← map_inv, ← map_mul] at he
  have ht := ((pair_one θ (g * h⁻¹) 1).mp he).2.2
  exact inv_eq_one.mp ht.symm

theorem identify {g : K} (hc : ∀ x, Commute g x) (hg : θ g = g) : L θ g = R θ g := by
  rw [← mul_inv_eq_one, ← map_inv, LR, pair_one]
  exact ⟨hc,hg,rfl⟩

def twist : K × K →* K × K :=
  (θ.comp (MonoidHom.snd K K)).prod (MonoidHom.fst K K)

def step : Space θ →* Space θ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (diagonal θ)).comp (twist θ)) (by
    rintro ⟨a,b⟩ h
    change (QuotientGroup.mk (θ b,a) : Space θ) = 1
    have ha : ∀ x, Commute a x := h.1
    have ta : θ a = a := h.2.1
    have hb : b = a⁻¹ := h.2.2
    rw [QuotientGroup.eq_one_iff, hb, map_inv, ta]
    exact ⟨fun x => (ha x).inv_left, by change θ a⁻¹ = a⁻¹; rw [map_inv, ta],
      (inv_inv a).symm⟩)

theorem step_mk (a b : K) : step θ (QuotientGroup.mk (a,b)) =
    QuotientGroup.mk (θ b,a) := rfl

variable (hθ : ∀ g, θ (θ g) = g)
include hθ in
theorem step_four (g : Space θ) : step θ (step θ (step θ (step θ g))) = g := by
  obtain ⟨⟨a,b⟩, rfl⟩ := QuotientGroup.mk_surjective g
  rw [step_mk, step_mk, step_mk, step_mk, hθ, hθ]

/-- The inverse permutation implements `step` by right conjugation. -/
def S : P θ :=
  (⟨step θ, fun g => step θ (step θ (step θ g)), step_four θ hθ, step_four θ hθ⟩ : P θ)⁻¹

theorem S_four : S θ hθ ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two]
  ext g
  change step θ (step θ (step θ (step θ (step θ (step θ (step θ (step θ
    (step θ (step θ (step θ (step θ g))))))))))) = g
  rw [step_four θ hθ, step_four θ hθ, step_four θ hθ]

theorem turn_pair (a b : K) :
    rot (S θ hθ) (pair θ (a,b)) = pair θ (θ b,a) := by
  rw [rot_apply, mul_assoc, inv_mul_eq_iff_eq_mul]
  apply mul_left_cancel (a := (S θ hθ)⁻¹)
  rw [inv_mul_cancel_left]
  ext g
  change step θ ((QuotientGroup.mk (a,b) : Space θ) * (S θ hθ) g) =
    QuotientGroup.mk (θ b,a) * g
  have he : step θ ((S θ hθ) g) = g := step_four θ hθ g
  rw [map_mul, step_mk, he]

theorem turn_L (g : K) : rot (S θ hθ) (L θ g) = R θ g := by
  change rot _ (pair θ (g,1)) = pair θ (1,g)
  rw [turn_pair, map_one]

theorem turn_R (g : K) : rot (S θ hθ) (R θ g) = L θ (θ g) :=
  turn_pair θ hθ 1 g

end Product
end MagicWord.StageIII
