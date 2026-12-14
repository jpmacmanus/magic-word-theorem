import MagicWord.StageI.Arithmetic
import Mathlib.Tactic.Ring

/-! # The signed affine substitutions of §4.4 -/

namespace MagicWord.StageI

local instance : Fact (Nat.Prime 487) := ⟨by norm_num⟩

def signedMul (b : Bool) (a : I) := if b then -a else a

def Good (a : I) (b : Bool) : Prop := ∃ n : ℕ, a = signedMul b (g ^ n)

def aff (a h : I) (b : Bool) : F I →* F I :=
  FreeGroup.lift fun i => signed b (FreeGroup.of (a*i+h))

theorem Good.nz {a : I} {b : Bool} (h : Good a b) : bar a ≠ 0 := by
  obtain ⟨n, rfl⟩ := h
  have ht : IsUnit g := IsUnit.of_mul_eq_one _ g_two
  have hn := ((ht.pow n).map bar).ne_zero
  cases b <;> simpa only [signedMul, Bool.false_eq_true, if_false, if_true, map_neg, neg_ne_zero] using hn

theorem good_exists (a : I) (h : bar a ≠ 0) : ∃ b, Good a b := by
  rcases unit_pow a h with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact ⟨false,n,hn⟩
  · exact ⟨true,n,by change a = -(g ^ n); rw [← hn, neg_neg]⟩

theorem Good.mul {a d : I} {b e : Bool} (ha : Good a b) (hd : Good d e) :
    Good (a*d) (b ^^ e) := by
  obtain ⟨n,rfl⟩ := ha
  obtain ⟨m,rfl⟩ := hd
  refine ⟨n+m, ?_⟩
  cases b <;> cases e <;> simp [signedMul, pow_add]

theorem aff_comp (a h d k : I) (b e : Bool) :
    (aff d k e).comp (aff a h b) = aff (a*d) (h*d+k) (b ^^ e) := by
  ext i
  have eq : d * (a*i+h) + k = a*d*i+(h*d+k) := by ring
  cases b <;> cases e <;> simp [aff, signed, eq]

theorem affine {f : F I →* F I} (hf : Gamma f) : ∃ a h b, Good a b ∧ f = aff a h b := by
  have e : Good 1 false := ⟨0, (pow_zero g).symm⟩
  induction hf with
  | id =>
    refine ⟨1, 0, false, e, ?_⟩
    ext i; simp [aff, signed]
  | shift _ ih =>
    obtain ⟨a,h,b,ha,rfl⟩ := ih
    refine ⟨_,h*1+1,_,ha.mul e, ?_⟩
    rw [show shift = aff 1 1 false by ext i; simp [aff, signed, shift], aff_comp]
  | scale _ ih =>
    obtain ⟨a,h,b,ha,rfl⟩ := ih
    refine ⟨_,h*g+0,_,ha.mul (show Good g false from ⟨1, (pow_one _).symm⟩), ?_⟩
    rw [show scale = aff g 0 false by ext i; simp [aff, signed, scale], aff_comp]
  | flip _ ih =>
    obtain ⟨a,h,b,ha,rfl⟩ := ih
    refine ⟨_,h*(-1)+0,_,ha.mul (show Good (-1) true from ⟨0, by simp [signedMul]⟩), ?_⟩
    rw [show MagicWord.flip = aff (-1) 0 true by ext i; simp [aff, signed, MagicWord.flip], aff_comp]

set_option maxRecDepth 5000 in
theorem Good.at_one {a : I} {b : Bool} (h : Good a b) (ha : bar a = 1) : b = false := by
  cases b with
  | false => rfl
  | true =>
    obtain ⟨n, rfl⟩ := h
    have eq : (bar g ^ n) ^ 243 = 1 := by
      rw [pow_right_comm, ← g_order, pow_orderOf_eq_one, one_pow]
    have hx : bar g ^ n = -1 := by
      simp only [signedMul, if_true, map_neg, map_pow] at ha
      rw [← ha, neg_neg]
    rw [hx] at eq
    apply absurd eq
    have hn : Odd 243 := ⟨121, rfl⟩
    rw [hn.neg_pow, one_pow]; decide

theorem Good.at_neg {a : I} {b : Bool} (h : Good a b) (ha : bar a = -1) : b = true := by
  have hh := h.mul (show Good (-1) true from ⟨0, by simp [signedMul]⟩)
  have hb := hh.at_one (by rw [map_mul, ha, map_neg, map_one, neg_mul_neg, one_mul])
  cases b <;> simp_all

end MagicWord.StageI
