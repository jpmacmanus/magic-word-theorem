import MagicWord.Program.Basic
import MagicWord.StageIII.Construction

/-!
# Compact descriptions of Constructions 5.3 and 6.3

Store the fixed word and the substitution on generators separately. An occurrence
of an indexed generator only needs its index. The exponent $d/p^2$ has a
dedicated constructor, so even its binary digits need not be written out.
-/

namespace MagicWord.Program

variable {G : Type} [Group G]

private def pair (a b : Expr Two) := (c 0 a b).mul (c 1 b a)

private def block (a b : Expr Two) :=
  let d := a.br b
  (d.mul a).mul d

private def fstPair := pair (.gen false) (.gen true)
private def sndPair := pair (.gen true) (.gen false)
private def firstBlock := block fstPair sndPair
private def secondBlock := block sndPair fstPair

/-- The fixed word $U$. -/
def fixed : Expr Two :=
  let s := firstBlock.mul secondBlock
  let swapped := secondBlock.mul firstBlock
  ((s.mul swapped).pow StageII.half.val).mul s

/-- The word $\Phi(z_i)$. -/
def letter (i : I) : Expr Two :=
  let l := firstBlock.mul secondBlock.inv
  let d₀ := (fstPair.br sndPair).huge
  l.cj (d₀.pow i.val)

@[simp] theorem eval_fixed (a b : G) :
    Expr.eval (fun i : Two => if i then b else a) fixed = ev a b StageII.U := by
  rw [StageII.eval_U]
  simp only [fixed, firstBlock, secondBlock, block, fstPair, sndPair, pair,
    Expr.eval_mul, Expr.eval_pow, Expr.eval_br, eval_c, Expr.eval_gen,
    Bool.false_eq_true, if_false, if_true, StageII.alt, StageII.S, StageII.X, StageII.Y,
    StageII.D, StageII.P]

@[simp] theorem eval_letter (a b : G) (i : I) :
    Expr.eval (fun j : Two => if j then b else a) (letter i) =
      ev a b (StageII.Phi (FreeGroup.of i)) := by
  rw [StageII.Phi_of, StageII.map_letter, StageII.map_P, StageII.map_P, ev_x, ev_y]
  simp only [letter, firstBlock, secondBlock, block, fstPair, sndPair, pair,
    Expr.eval_cj, Expr.eval_mul, Expr.eval_inv, Expr.eval_pow, Expr.eval_huge, Expr.eval_br,
    eval_c, Expr.eval_gen, Bool.false_eq_true, if_false, if_true, StageII.letter,
    StageII.L, StageII.X, StageII.Y, StageII.D₀, StageII.D, StageII.P]

/-- The four inputs are $a,b$ and the values of $U,W_2$ on the first pair.
Conjugation by $Y$ transports the second factor to the second pair. -/
def last : Expr (Two ⊕ Two) :=
  let a : Expr (Two ⊕ Two) := .gen (.inl false)
  let b : Expr (Two ⊕ Two) := .gen (.inl true)
  let u : Expr (Two ⊕ Two) := .gen (.inr false)
  let w : Expr (Two ⊕ Two) := .gen (.inr true)
  let y := (a.pow 122).cj b
  let e := u.mul ((u.inv.mul w).cj y)
  ((a.br y).cj b).mul e.inv

def lastValues (a b u w : G) : Two ⊕ Two → G
  | .inl false => a
  | .inl true => b
  | .inr false => u
  | .inr true => w

theorem eval_last (a b : G) (W : F Two) :
    Expr.eval (lastValues a b (ev a (StageIII.opposite a (cj (a ^ 122) b)) StageII.U)
      (ev a (StageIII.opposite a (cj (a ^ 122) b)) W)) last =
      ev a b (StageIII.magic StageII.U W) := by
  rw [StageIII.magic_eval]
  simp only [last, Expr.eval_mul, Expr.eval_inv, Expr.eval_cj, Expr.eval_pow, Expr.eval_br,
    Expr.eval_gen, lastValues, StageIII.E, StageIII.value, map_mul (ev a _), map_inv (ev a _),
    StageIII.rot_apply, cj]

end MagicWord.Program
