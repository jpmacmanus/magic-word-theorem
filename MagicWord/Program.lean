import MagicWord.Program.First
import MagicWord.Program.Last
import MagicWord.Theorem

/-!
# Executable output and its meaning

The input-dependent part of the output is a compact expression on the
alphabet I. Its interpretation as a two-letter word always uses the same
fixed expressions `letter`, `fixed` and `last`. This separation keeps large
powers symbolic even when running the compiler on concrete presentations.
-/

namespace MagicWord.Program

variable {G H S : Type} [Group G] [Group H]

/-- Evaluation is natural in the ambient group. -/
theorem map_eval (f : G →* H) (z : S → G) (e : Expr S) :
    f (Expr.eval z e) = Expr.eval (f ∘ z) e := by
  induction e <;> simp only [Expr.eval, map_one, map_mul, map_inv, map_pow,
    map_C, map_ev, Function.comp_apply, *]

/-- The part of the output which depends on the input presentation and word. -/
def compile [Encodable S] (R : List (F S)) (W : F S) : Expr I :=
  first (Embedding.compress R) (FreeGroup.lift Embedding.encode W)

/-- Interpret an expression by first substituting the Stage II letters and
then applying the fixed outer expression of Stage III. -/
def run (a b : G) (e : Expr I) : G :=
  let c := StageIII.opposite a (cj (a ^ 122) b)
  let z := fun i : Two => if i then c else a
  let u := Expr.eval z fixed
  let w := Expr.eval (fun i => Expr.eval z (letter i)) e
  Expr.eval (lastValues a b u w) last

theorem run_compile [Encodable S] (a b : G) (R : List (F S)) (W : F S) :
    run a b (compile R W) = ev a b (magicWord R W) := by
  let t := StageIII.opposite a (cj (a ^ 122) b)
  let f := (ev a t).comp StageII.Phi
  have hs : (fun i => Expr.eval (fun j : Two => if j then t else a) (letter i)) =
      f ∘ FreeGroup.of := funext (eval_letter a t)
  have he : Expr.eval (f ∘ FreeGroup.of) (compile R W) = ev a t (uncanny R W) := by
    rw [← map_eval, compile, eval_first]
    rfl
  unfold run
  dsimp only
  rw [eval_fixed, hs, he]
  rw [magicWord]
  exact eval_last a b (uncanny R W)

def denote (e : Expr I) : F Two := run x y e

/-- The compact result denotes exactly the free group element in Theorem 6.2. -/
theorem denote_compile [Encodable S] (R : List (F S)) (W : F S) :
    denote (compile R W) = magicWord R W := by
  rw [denote, run_compile]
  have he : ev x y = MonoidHom.id (F Two) := ev_self (MonoidHom.id _)
  rw [he]; rfl

/-- A signed letter is a generator and a Boolean. The positive sign is true,
as in Mathlib's `FreeGroup.mk`. -/
abbrev InputWord (n : ℕ) := List (Fin n × Bool)

/-- A literal finite-input interface, including the case of no generators. -/
def algorithm {n : ℕ} (rs : List (InputWord n)) (w : InputWord n) : Expr I :=
  compile (rs.map FreeGroup.mk) (FreeGroup.mk w)

/-- Conversion to a list of output letters. This total function specifies
the expanded output. To compute on examples, retain the compact expression. -/
def expand (e : Expr I) : List (Two × Bool) := (denote e).toWord

theorem expand_algorithm {n : ℕ} (rs : List (InputWord n)) (w : InputWord n) :
    FreeGroup.mk (expand (algorithm rs w)) =
      magicWord (rs.map FreeGroup.mk) (FreeGroup.mk w) := by
  rw [expand, FreeGroup.mk_toWord, algorithm, denote_compile]

/-- Theorem 6.2 for numbered finite alphabets and literal lists of letters. -/
theorem correct {n : ℕ} (rs : List (InputWord n)) (w : InputWord n) :
    let R := rs.map FreeGroup.mk
    let W := FreeGroup.mk w
    let V := denote (algorithm rs w)
    V ∈ commutator (F Two) ∧ ∀ neg : Bool,
      (proj R W = 1 → q3 neg V V = 1) ∧
      (proj R W ≠ 1 → CentralCover (FP R) (G3 neg V) ∧
        ∀ m : ℕ, 0 < m → m < 487 → q3 neg V V ^ m ≠ 1) := by
  dsimp only [algorithm]
  rw [denote_compile]
  exact magicWordTheorem _ _

end MagicWord.Program
