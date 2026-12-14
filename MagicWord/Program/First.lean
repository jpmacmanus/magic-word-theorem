import MagicWord.Program.Basic
import MagicWord.StageI.Words

/-!
# An expression for Construction 4.5

Retain a test as an input word and its type until the arguments are known.
In particular we never form the expanded $S_i$ or $T_*$ to read their letters.
The proof of correctness applies to any group in which the letters are evaluated.
-/

namespace MagicWord.Program

open StageI

namespace First

/-- The three tests per relator and the one exceptional test. -/
inductive Test where
  | plain (r : F Two)
  | byX (r : F Two)
  | byY (r : F Two)
  | exceptional (w : F Two)

/-- Its meaning in the free group, used only in the correctness proof. -/
def Test.word : Test → F Two
  | .plain r => S r
  | .byX r => cj (S r) x
  | .byY r => cj (S r) y
  | .exceptional w => star w

def triple (r : F Two) : List Test := [.plain r, .byX r, .byY r]

theorem test_words (R : List (F Two)) :
    (R.flatMap triple).map Test.word = tests R := by
  induction R with
  | nil => rfl
  | cons _ _ ih => simp [triple, tests, Test.word] at ih ⊢; exact ih

/-- Share both recovery expressions across the occurrences of the input letters. -/
def Test.read (a b : Expr I) (t : Test) : Expr I :=
  let replace := subst (c 0 a b) (c 1 a b)
  match t with
  | .plain r => replace r
  | .byX r => (replace r).cj a
  | .byY r => (replace r).cj b
  | .exceptional w => ((replace w).br (c 2 a b)).br (c 3 a b)

def letter (z : I → Expr I) (j : I) : Expr I :=
  ((z j).inv.mul (z 0)).mul (z (-j)).inv

def pair (z : I → Expr I) (t : Test) (u : I) : Expr I :=
  t.read (letter z u) (letter z (488*u))

def cycle (z : I → Expr I) (t : Test) (u : I) : Expr I :=
  ((pair z t u).mul (pair z t (ω*u))).mul (pair z t (ω*(ω*u)))

def product (l : List (Expr I)) : Expr I := l.foldr Expr.mul Expr.one

def positive (R : List (F Two)) (W : F Two) (z : I → Expr I) : Expr I :=
  let l := ((R.flatMap triple).zipIdx 1).map fun t => cycle z t.1 (g ^ t.2)
  (product l).mul (pair z (.exceptional W) 1)

variable {G : Type} [Group G] (f : I → G)

@[simp] theorem eval_read (a b : Expr I) (t : Test) :
    Expr.eval f (t.read a b) = ev (Expr.eval f a) (Expr.eval f b) t.word := by
  cases t <;> simp [Test.read, Test.word]

@[simp] theorem eval_letter (z : I → Expr I) (j : I) :
    Expr.eval f (letter z j) = N (Expr.eval f ∘ z) j := by simp [letter, N]

@[simp] theorem eval_pair (z : I → Expr I) (t : Test) (u : I) :
    Expr.eval f (pair z t u) = atPair (Expr.eval f ∘ z) t.word u := by
  simp only [pair, atPair, eval_read, eval_letter]

@[simp] theorem eval_cycle (z : I → Expr I) (t : Test) (u : I) :
    Expr.eval f (cycle z t u) = orbit (Expr.eval f ∘ z) t.word u := by simp [cycle, orbit]

@[simp] theorem eval_product (l : List (Expr I)) :
    Expr.eval f (product l) = (l.map (Expr.eval f)).prod := by
  induction l with
  | nil => simp [product]
  | cons e t ih =>
    rw [show product (e :: t) = e.mul (product t) by rfl, Expr.eval_mul, ih,
      List.map_cons, List.prod_cons]

theorem eval_positive (R : List (F Two)) (W : F Two) (z : I → Expr I) :
    Expr.eval f (positive R W z) = Dplus R W (Expr.eval f ∘ z) := by
  simp only [positive, Expr.eval_mul, eval_product, List.map_map, Function.comp_def, eval_cycle,
    eval_pair, Dplus, ← test_words, List.zipIdx_map, Prod.map, Test.word]
  rfl

end First

open First in
def first (R : List (F Two)) (W : F Two) : Expr I :=
  let z : I → Expr I := Expr.gen
  let d := (positive R W z).mul (positive R W (fun i => (z (-i)).inv)).inv
  ((z 1).inv.br (z 0)).mul d

theorem eval_first (R : List (F Two)) (W : F Two) :
    Expr.eval FreeGroup.of (first R W) = W1 R W := by
  simp only [first, Expr.eval_mul, Expr.eval_br, Expr.eval_inv, Expr.eval_gen,
    First.eval_positive, Function.comp_def, W1, A, D]
  rfl

end MagicWord.Program
