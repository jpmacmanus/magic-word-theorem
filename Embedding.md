# The bounded presentation used in §4.1

**Proposition.** Given a finite presentation $G=\langle S\mid R\rangle$ with numbered generators, one can effectively construct seventeen words $Q$ in two letters and a substitution $E\colon S\to F(x,y)'$ inducing an embedding
$$
G\hookrightarrow B=\langle x,y\mid Q\rangle.
$$
In particular the image lies in $B'$. This supplies the bound $17\leq 26$ in §4.1 and also the derived subgroup condition in the proof of Theorem 6.2.

The Lean statements are `MagicWord.Embedding.embedding`, `length_compress` and `encode_mem` in [Compression.lean](MagicWord/Embedding/Compression.lean). The first asserts for every word $w$ that $E(w)=_B1$ if and only if $w=_G1$. The count refers to a list, so a repeated or empty relator causes no difficulty. Permutations act on the left, $x^y=y^{-1}xy$ and $[x,y]=x^{-1}y^{-1}xy$.

## Reduction to two generators

Use the following explicit version of the two-generator embedding of [Higman, Neumann and Neumann](https://doi.org/10.1112/jlms/s1-24.4.247). For the generator numbered $i\in\mathbb N$, substitute
$$
E_i(x,y)=[y^{x^{2i+1}},y].
$$
The target presentation has generators $x,y$ and just the substituted relators. This gives a homomorphism from $G$. To prove injectivity, write $g_i$ for the corresponding element of $G$, taking $g_i=1$ at unused numbers. Act on $\mathbb Z\times\mathbb Z\times G$. Let $x$ translate the first coordinate by $1$. Let $y$ preserve the first coordinate and act on the other two by

$$
\begin{array}{cl}
(j,h)\mapsto(j+1,h) & \text{on fibre }0,\\
(j,h)\mapsto(j,g_i^j h) & \text{on fibre }2i+1,\\
(j,h)\mapsto(j,h) & \text{elsewhere}.
\end{array}
$$

The only possible common fibre of the supports of $y$ and $y^{x^{2i+1}}$ is $0$, since two positive odd integers have even difference. There the commutator sends $(j,h)$ to $(j,g_i^{-j}g_i^{j+1}h)=(j,g_i h)$. Thus the substituted letters act as the faithful left regular action on every height of fibre $0$, and trivially elsewhere. This model satisfies the substituted relators and separates every nonidentity element of $G$.

See `TwoGenerators.realise` in [TwoGeneratorsModel.lean](MagicWord/Embedding/TwoGeneratorsModel.lean) and `TwoGenerators.embedding` in [TwoGenerators.lean](MagicWord/Embedding/TwoGenerators.lean).

## The six-generator presentation

Apply the preceding reduction and denote the result by $A=\langle a,b\mid R_0,\ldots,R_{n-1}\rangle$. Let $q$ be the least prime larger than $n$ and $d$ the least natural number whose residue generates $\mathbb F_q^\times$. Both searches terminate by infinitude of the primes and cyclicity of the multiplicative group of a finite field. The test for $d$ checks coprimality and exponents $0\leq k<q$, as in [CompressionPrime.lean](MagicWord/Embedding/CompressionPrime.lean).

Write $X=\{a,b\}$ and $U=\{u,v\}$. Form a group $P$ on $a,b,u,v,t,s$ with the following relations.

| Relations | Range | Count |
| --- | --- | ---: |
| $t^q=1$, $t^s=t^d$ | | 2 |
| $[w,s]=1$ | $w\in X\cup U$ | 4 |
| $[w^t,c]=1$ | $w\in X$, $c\in U$ | 4 |
| $[w,z^u]=1$ | $w,z\in X$ | 4 |
| $w^v=ww^u$ | $w\in X$ | 2 |
| $\prod_{i=0}^{n-1}R_i(a,b)^{t^i}=1$ | increasing order | 1 |

The fourth and fifth rows are the mitosis relations of [Baumslag, Dyer and Heller, §4](https://doi.org/10.1016/0022-4049(80)90040-7). They allow one to deduce that an element of $\langle a,b\rangle$ commuting with both $u$ and $v$ is trivial.

### The original relations hold in $P$

Conjugating the third row by powers of $s$ gives $[w^{t^{d^k}},c]=1$. Since $t^q=1$ and the powers of $d$ cover every nonzero residue, conjugating further by $t^i$ gives
$$
[w^{t^j},c^{t^i}]=1 \qquad (i\not\equiv j\bmod q).
$$
Fix $i<n$ and $c\in U$. Every factor of the last row except possibly the $i$th commutes with $c^{t^i}$. Since their product is $1$, the $i$th factor belongs to the same centraliser. This uses no commutativity between the factors. Conjugating back gives $[R_i(a,b),c]=1$.

Set $L=\langle a,b\rangle\leq P$. The fourth row gives $[L,L^u]=1$, so $w\mapsto ww^u$ defines a homomorphism on $L$. By the fifth row this homomorphism agrees with conjugation by $v$ on the generators and hence on all of $L$. Taking $r=R_i(a,b)$ gives $r=r^v=rr^u=r^2$, so $r=1$. Thus the assignment $a\mapsto a$, $b\mapsto b$ defines a homomorphism $A\to P$.

See `Compression.forces` in [CompressionCore.lean](MagicWord/Embedding/CompressionCore.lean).

### The map $A\to P$ is injective

Take three disjoint countably infinite sets $D_1,D_2,D_3$, with union $D$. On $D\times A$ let $A$ act by left multiplication over $D_1$ and trivially elsewhere. Let $u$ exchange $D_1$ and $D_2$ and fix $D_3$ pointwise. Choose a permutation $v$ of $D$ with $v^{-1}(D_1)=D_1\cup D_2$, using bijections $D_1\cup D_2\to D_1$ and $D_3\to D_2\cup D_3$. Both permutations preserve the $A$ coordinate. Conjugation by $u$ gives a commuting copy over $D_2$, and conjugation by $v$ acts diagonally over $D_1\cup D_2$. This realises the fourth and fifth rows faithfully on $A$.

Place this entire action over fibre $0$ of $\mathbb F_q\times D\times A$, with trivial action elsewhere. On the first coordinate alone let $t$ act by translation by $1$ and $s$ by multiplication by $d^{-1}$. Then $s^{-1}ts=t^d$ and $s$ centralises each permutation supported over fibre $0$. Conjugating such a permutation by $t$ moves its support to fibre $-1$, giving the third row. Each factor of the last row is trivial because the original relators hold in $A$. The resulting representation of $P$ restricts to a faithful representation of $A$, as required.

See `Compression.realise` in [CompressionModel.lean](MagicWord/Embedding/CompressionModel.lean) and `Compression.middle_embedding` in [Compression.lean](MagicWord/Embedding/Compression.lean).

## Composition

Apply the first substitution once more to the six letters of $P$. This preserves the count of seventeen relators. Composing the three substitutions gives the claimed embedding. Each initial $E_i$ is a commutator, so its image under each subsequent substitution belongs to the derived subgroup of the corresponding free group. The two constructions by permutations prove injectivity only. Computing the output requires just the two integer searches, word operations and substitutions.

## Checking the embedding separately

Run `lake build MagicWord.Embedding.Bound` from the repository root. [Bound.lean](MagicWord/Embedding/Bound.lean) defines the induced map `inclusion R` between the two Mathlib presented groups. Its lemmas `inclusion_proj`, `inclusion_injective` and `inclusion_le` identify the map on words, prove injectivity and put its image in the derived subgroup. For a list of exactly 26 relators, `padded R` appends nine empty words. Theorems `length_padded` and `padded_embedding` verify the count and the same embedding. The main construction uses the shorter list.

The following example computes all seventeen reduced lengths for the presentation with relators $x^2,y^3,[x,y]$. Evaluating the lengths forces Lean to compute the words themselves.

```lean
import MagicWord.Embedding.Bound
import Mathlib.GroupTheory.FreeGroup.Reduce
open MagicWord

#print axioms Embedding.inclusion_injective
#print axioms Embedding.inclusion_le
#print axioms Embedding.padded_embedding
#eval (Embedding.compress [x^2, y^3, br x y]).map (fun r => r.toWord.length)
-- [200, 178, 110, 122, 134, 146, 208, 220, 216, 228, 120, 128, 132, 140, 116, 128, 1216]
```
