import MagicWord.StageII.Arithmetic

/-!
# The three substitutions in Lemma 5.4

The alternating word interchanges the two factors by conjugation. The odd
exponent in the first centrality relation therefore forces their equality.
We then obtain the shift, the dilation and the signed reflection.
-/

namespace MagicWord.StageII
open StageI

variable {G : Type} [Group G]

private lemma alt_l (s s' : G) : s * alt s' s = alt s s' * s' := by
  have h : SemiconjBy s (s' * s) (s * s') := (mul_assoc _ _ _).symm
  rw [alt, alt, ← mul_assoc, (h.pow_right _).eq, mul_assoc]

theorem alt_eq (s s' : G) (h : alt s' s = alt s s')
    (hc : Commute (alt s s' ^ p) s) : s = s' := by
  have hs := alt_l s s'
  have hs' := alt_l s' s
  rw [h] at hs hs'
  let u := alt s s'
  change s * u = u * s' at hs
  change s' * u = u * s at hs'
  have he : Commute s (u ^ 2) := by
    show s * u ^ 2 = u ^ 2 * s
    rw [sq, ← mul_assoc, hs, mul_assoc, hs', ← mul_assoc]
  have ho : s * u ^ p = u ^ p * s' := by
    rw [show p = 2 * 243 + 1 by rfl, pow_succ, pow_mul, ← mul_assoc, (he.pow_right 243).eq,
      mul_assoc, hs, ← mul_assoc]
  exact mul_left_cancel (hc.eq.trans ho)

theorem commute_XY (a b : G) (hs : S b a = S a b) : Commute (X a b) (Y a b) := hs.symm

theorem commute_SL (a b : G) (hs : S b a = S a b) : Commute (S a b) (L a b) := by
  have h := commute_XY a b hs
  exact ((Commute.refl _).mul_left h.symm).mul_right (h.mul_left (Commute.refl _)).inv_right

theorem D_sq (a b : G) (hs : S b a = S a b) :
    S a b * D a b = D a b ^ 2 * S a b := by
  calc
    _ = D a b ^ 2 * S b a := by
      simp only [S, Y, X, D_swap a b, sq]
      unfold D br
      group
    _ = _ := by rw [hs]

private theorem iter_sq {s t : G} (h : s * t = t ^ 2 * s) (n : ℕ) :
    s ^ n * t = t ^ (2 ^ n) * s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : SemiconjBy s t (t ^ 2) := h
    rw [pow_succ' s, mul_assoc, ih, ← mul_assoc, (h'.pow_right _).eq,
      ← pow_mul, pow_succ' 2, mul_assoc]

theorem D_order (a b : G) (hs : S b a = S a b)
    (hc : Commute ((S a b ^ period) ^ p) (D a b)) :
    D₀ a b ^ (p ^ 2) = 1 := by
  rw [← pow_mul] at hc
  have hh := iter_sq (D_sq a b hs) (period * p)
  rw [hc.eq, ← d_succ, pow_succ] at hh
  have hd : D a b ^ d = 1 := mul_right_cancel (by rw [one_mul]; exact (mul_right_cancel hh).symm)
  rw [D₀, ← pow_mul, rootIndex_mul, hd]

theorem D₀_sq (a b : G) (hs : S b a = S a b) :
    S a b * D₀ a b = D₀ a b ^ 2 * S a b := by
  have h : SemiconjBy (S a b) (D a b) (D a b ^ 2) := D_sq a b hs
  rw [D₀, (h.pow_right _).eq, ← pow_mul, ← pow_mul, Nat.mul_comm 2]

theorem D₀_scale {s t : G} (h : s * t = t ^ 2 * s) (ht : t ^ (p ^ 2) = 1) (i : I) :
    t ^ i.val * s = s * t ^ (g * i).val := by
  have h' : SemiconjBy s t (t ^ 2) := h
  rw [(h'.pow_right _).eq, ← pow_mul, ← pow_index ht i (2 * (g * i).val)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ← mul_assoc, twice_g, one_mul]

theorem commute_period {s t : G} (h : s * t = t ^ 2 * s) (ht : t ^ (p ^ 2) = 1) :
    Commute (s ^ period) t := by
  have ht' : t ^ (2 ^ period) = t ^ 1 := by
    apply pow_eq_pow_of_modEq _ ht
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, two_period]
  rw [pow_one] at ht'
  exact (iter_sq h period).trans (by rw [ht'])

theorem letter_shift (a b : G) (ht : D₀ a b ^ (p ^ 2) = 1) (i : I) :
    letter a b (i+1) = cj (letter a b i) (D₀ a b) := by
  simp only [letter, pow_index_add ht, show (1 : I).val = 1 by rfl, pow_one, cj, mul_inv_rev, mul_assoc]

theorem letter_scale (a b : G) (hs : S b a = S a b) (ht : D₀ a b ^ (p ^ 2) = 1) (i : I) :
    letter a b (g*i) = cj (letter a b i) (S a b) := by
  have h := D₀_scale (D₀_sq a b hs) ht i
  have hl := (commute_SL a b hs).eq
  have aux (l s t v : G) (htv : t * s = s * v) (hls : s * l = l * s) :
      cj (cj l t) s = cj l v := by
    calc
      _ = (t * s)⁻¹ * l * (t * s) := by unfold cj; group
      _ = _ := by rw [htv, mul_inv_rev, mul_assoc, ← mul_assoc l, ← hls]; unfold cj; group
  exact (aux _ _ _ _ h hl).symm

theorem letter_flip (a b : G) (ht : D₀ a b ^ (p ^ 2) = 1) (i : I) :
    (letter a b (-i))⁻¹ = letter b a i := by
  simp only [letter, L_swap a b, D₀_swap a b, pow_index_neg ht, inv_pow, cj, mul_inv_rev,
    inv_inv, mul_assoc]

end MagicWord.StageII
