import MagicWord.StageII.Words
import MagicWord.FourWords

/-!
# Reversing the change of variables in Lemma 5.4

The diagonal copy of M in the permutation group of M × M realises the
two-coordinate wreath product in the proof. The permutation k is the
product of a translation in the first coordinate and the transposition.
-/

namespace MagicWord.StageII

namespace Double

variable {M : Type} [Group M]

abbrev H (M : Type) := Equiv.Perm (M × M)

def diag : M →* H M where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.mulLeft g)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [mul_assoc]

theorem diag_injective : Function.Injective (diag (M := M)) := by
  intro a b h
  have e := congrArg (fun f : H M => (f (1,1)).1) h
  simpa [diag] using e

def k (s l : M) : H M where
  toFun u := (s * l * u.2, u.1)
  invFun u := (u.2, (s * l)⁻¹ * u.1)
  left_inv u := by simp only [inv_mul_cancel_left]
  right_inv u := by simp only [mul_inv_cancel_left]

theorem k_sq (s l : M) : k s l ^ 2 = diag s * diag l := by
  rw [sq, ← map_mul]
  ext <;> rfl

theorem k_comm (s l : M) (hc : Commute s l) : Commute (k s l) (diag s) := by
  show k s l * diag s = diag s * k s l
  ext u
  · change s * l * (s * u.2) = s * (s * l * u.2)
    rw [← mul_assoc, mul_assoc s l s, ← hc.eq, mul_assoc]
  · rfl

private theorem recover_D {t s k h : M} (ht : s * t = t ^ 2 * s) (hkh : k * h = s)
    (hhk : h * k = s) : D (t⁻¹ * k * t⁻¹) (t * h * t) = t := by
  let a := t⁻¹ * k * t⁻¹
  let b := t * h * t
  have hab : a * b = t * s := by
    calc
      _ = t⁻¹ * (k * h) * t := by dsimp [a, b]; group
      _ = _ := by rw [hkh, mul_assoc, ht, sq]; group
  have hba : b * a = t * s * t⁻¹ := by
    rw [← hhk]
    dsimp [a, b]
    group
  change a⁻¹ * b⁻¹ * a * b = t
  rw [← mul_inv_rev, mul_assoc, hba, hab]
  group

theorem recover (t s l : M) (ht : s * t = t ^ 2 * s) (hc : Commute s l) :
    ∃ a b : H M, D a b = diag t ∧ S a b = diag s ∧ S b a = diag s ∧ L a b = diag l := by
  let h := (k s l)⁻¹ * diag s
  have hkh : k s l * h = diag s := by simp [h]
  have hhk : h * k s l = diag s := by
    rw [show h = _ from rfl, mul_assoc, ← (k_comm s l hc).eq, inv_mul_cancel_left]
  let a := (diag t)⁻¹ * k s l * (diag t)⁻¹
  let b := diag t * h * diag t
  have hd : D a b = diag t := recover_D (by rw [← map_mul, ht, map_mul, map_pow]) hkh hhk
  have hx : X a b = k s l := by rw [X, hd]; dsimp [a]; group
  have hy : X b a = h := by rw [X, D_swap, hd]; dsimp [b]; group
  refine ⟨a, b, hd, ?_, ?_, ?_⟩
  · rw [S, Y, hx, hy, hkh]
  · rw [S, Y, hy, hx, hhk]
  · rw [L, Y, hx, hy]
    change k s l * ((k s l)⁻¹ * diag s)⁻¹ = diag l
    rw [mul_inv_rev, inv_inv, ← mul_assoc, (k_comm s l hc).inv_right.eq,
      mul_assoc, ← sq, k_sq, inv_mul_cancel_left]

end Double

private theorem four {M : Type} [Group M] (w : Fin 4 → M) :
    ∃ (H : Type) (_ : Group H) (i : M →* H) (a b : H), Function.Injective i ∧
      a ^ p = 1 ∧ b ^ p = 1 ∧ (∀ j, C j a b = i (w j)) ∧ ∀ j, C j b a = 1 :=
  ⟨FourWords.Real M, inferInstance, FourWords.inc, FourWords.a w, FourWords.b w,
    FourWords.inc_injective, FourWords.a_pow w, FourWords.b_pow w, FourWords.C_ab w,
    FourWords.C_ba w⟩

private theorem prescribe {M : Type} [Group M] (r u : M) :
    ∃ (H : Type) (_ : Group H) (i : M →* H) (a b : H), Function.Injective i ∧
      a ^ p = 1 ∧ b ^ p = 1 ∧ P a b = i r ∧ P b a = i u := by
  let w : Fin 4 → M := fun j => if j = 0 then r else if j = 1 then u else 1
  obtain ⟨H, iH, i, a, b, hi, ha, hb, h, h'⟩ := four w
  refine ⟨H, iH, i, a, b, hi, ha, hb, ?_, ?_⟩
  · rw [P, h, h', mul_one]; rfl
  · rw [P, h', h, one_mul]; rfl

/-- Prescribe the two variables in the change of coordinates using Proposition 3.2. -/
theorem realise_pair {M : Type} [Group M] (t s l : M) (ht : s * t = t ^ 2 * s)
    (hc : Commute s l) :
    ∃ (H : Type) (_ : Group H) (i : M →* H) (a b : H), Function.Injective i ∧
      a ^ p = 1 ∧ b ^ p = 1 ∧ D (P a b) (P b a) = i t ∧
      S (P a b) (P b a) = i s ∧ S (P b a) (P a b) = i s ∧ L (P a b) (P b a) = i l := by
  obtain ⟨r, u, hd, hs, hs', hl⟩ := Double.recover t s l ht hc
  obtain ⟨H, hH, i, a, b, hi, hap, hbp, ha, hb⟩ := prescribe r u
  refine ⟨H, hH, i.comp Double.diag, a, b, hi.comp Double.diag_injective, hap, hbp, ?_⟩
  simp only [ha, hb, MonoidHom.comp_apply, ← map_S, hs, hs', true_and]
  constructor
  · rw [D, ← map_br, ← hd]; rfl
  · rw [← hl]
    simp only [L, Y, X, D, map_mul, map_inv, map_br]

end MagicWord.StageII
