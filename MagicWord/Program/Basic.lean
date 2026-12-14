import MagicWord.StageII.Words
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Compact expressions for free words

Expressions record syntax only. A call to one of the four fixed words stores
its two arguments. A substitution stores the finite input word and its two
arguments. The unique exceptional exponent from Construction 5.3 has its own
constructor, so even its binary expansion need not be computed.
-/

namespace MagicWord.Program

inductive Expr (S : Type) where
  | one
  | gen (i : S)
  | mul (a b : Expr S)
  | inv (a : Expr S)
  | pow (a : Expr S) (n : ℕ)
  | huge (a : Expr S)
  | call (i : Fin 4) (a b : Expr S)
  | applyWord (w : List (Two × Bool)) (a b : Expr S)
  deriving Repr

variable {S G : Type} [Group G]

def Expr.cj (a b : Expr S) := (b.inv.mul a).mul b
def Expr.br (a b : Expr S) := ((a.inv.mul b.inv).mul a).mul b
def c (i : Fin 4) (a b : Expr S) := Expr.call i a b
def subst (a b : Expr S) (w : F Two) := Expr.applyWord w.toWord a b

def Expr.eval (z : S → G) : Expr S → G
  | .one => 1
  | .gen i => z i
  | .mul a b => a.eval z * b.eval z
  | .inv a => (a.eval z)⁻¹
  | .pow a n => a.eval z ^ n
  | .huge a => a.eval z ^ StageII.rootIndex
  | .call i a b => C i (a.eval z) (b.eval z)
  | .applyWord w a b => ev (a.eval z) (b.eval z) (FreeGroup.mk w)

variable (z : S → G) (a b : Expr S)

@[simp] theorem Expr.eval_one : Expr.eval z .one = 1 := rfl
@[simp] theorem Expr.eval_gen (i : S) : Expr.eval z (.gen i) = z i := rfl
@[simp] theorem Expr.eval_mul : Expr.eval z (a.mul b) = a.eval z * b.eval z := rfl
@[simp] theorem Expr.eval_inv : Expr.eval z a.inv = (a.eval z)⁻¹ := rfl
@[simp] theorem Expr.eval_pow (n : ℕ) : Expr.eval z (a.pow n) = a.eval z ^ n := rfl
@[simp] theorem Expr.eval_huge : Expr.eval z a.huge = a.eval z ^ StageII.rootIndex := rfl
@[simp] theorem Expr.eval_cj : Expr.eval z (a.cj b) = MagicWord.cj (a.eval z) (b.eval z) := rfl
@[simp] theorem Expr.eval_br : Expr.eval z (a.br b) = MagicWord.br (a.eval z) (b.eval z) := rfl
@[simp] theorem eval_c (z : S → G) (i : Fin 4) (a b : Expr S) :
    Expr.eval z (c i a b) = C i (a.eval z) (b.eval z) := rfl
@[simp] theorem eval_subst (w : F Two) :
    Expr.eval z (subst a b w) = ev (a.eval z) (b.eval z) w := by
  rw [subst, Expr.eval, FreeGroup.mk_toWord]

end MagicWord.Program
