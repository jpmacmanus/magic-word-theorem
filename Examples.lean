import MagicWord

/-!
# Executable checks

Run with `lake env lean Examples.lean`. These evaluate the finite input
and output data. Do not expand the Stage II exponent on a machine.
-/

open MagicWord MagicWord.Program

namespace Examples

/-- Number of syntax nodes, counting the list argument of applyWord as
payload. A call counts once plus its two argument trees. -/
def nodes {S : Type} : Expr S → ℕ
  | .gen _ | .one => 1
  | .call _ a b | .mul a b | .applyWord _ a b => 1 + nodes a + nodes b
  | .huge a | .pow a _ | .inv a => 1 + nodes a

/-- Total length of literal word arguments in an expression. -/
def letters {S : Type} : Expr S → ℕ
  | .gen _ | .one => 0
  | .call _ a b | .mul a b => letters a + letters b
  | .applyWord w a b => w.length + letters a + letters b
  | .huge a | .pow a _ | .inv a => letters a

def sample := [x ^ 2, y ^ 3, br x y]
def lengths := (Embedding.compress sample).map fun r => r.toWord.length
#eval lengths
#guard lengths == [200,178,110,122,134,146,208,220,216,228,120,128,132,140,116,128,1216]

-- On the numbered alphabet, the relators are a² and b³.
def rels : List (InputWord 2) :=
  [[(0,true),(0,true)], [(1,true),(1,true),(1,true)]]
def marked : InputWord 2 := [(0,false),(1,false),(0,true),(1,true)]
def data := algorithm rels marked
#eval (nodes data, letters data)
#guard nodes data == 16268
#guard letters data > 0

-- The empty presentation and empty word are admissible, including rank zero.
#eval (nodes (algorithm (n := 0) [] []), letters (algorithm (n := 0) [] []))
#guard nodes (algorithm (n := 0) [] []) == 16268
#guard nodes fixed == 456
#guard nodes (letter 123) == 225
#guard nodes last == 51

end Examples
