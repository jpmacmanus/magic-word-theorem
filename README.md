*The following text is AI-generated.*

# The Magic Word Theorem

A Lean 4 proof of Theorem 6.2 of Joseph P. MacManus and Vladimir Vankov, *Undecidability in two-relator presentations and four-manifolds*. The formalisation covers the construction and proof in §§3–6, including the bounded presentation needed in §4.1. It stops before the applications in §7.

**Start with [Referee.lean](Referee.lean).** The declaration `Referee.theorem_6_2` spells out both presentations and the conclusion in Mathlib. The only construction from the project used in its statement is the function producing the word. The [embedding check](EmbeddingCheck.lean) is independent of the three stages. There is also a [two-page proof of the embedding](docs/Embedding.pdf) and a [version with links to Lean](Embedding.md).

## Statement

Given a finite presentation $G=\langle S\mid R\rangle$ and $W\in F(S)$, the algorithm produces a single word $V=W_*\in F(a,b)'$. For each $\varepsilon\in\{1,-1\}$ put

$$
\mathcal G^\varepsilon(V)=
\langle a,b\mid b^{-1}a^{488}b=a^{\varepsilon 487},\quad V^{-1}b^{-1}Vb=1\rangle.
$$

* If $W=1$ in $G$, then $V=1$ in $\mathcal G^\varepsilon(V)$.
* If $W\ne1$ in $G$, some subgroup $L\leq \mathcal G^\varepsilon(V)$ admits a surjection $\pi\colon L\to G$ with $\ker\pi\leq Z(L)$. Moreover $V^k\ne1$ in $\mathcal G^\varepsilon(V)$ for $0<k<487$.

In fact [`magicWordDivisibility`](MagicWord/Theorem.lean) proves in the second case that $487$ divides every natural number $k$ with $V^k=1$. This includes infinite order. The choice of sign occurs only after the word has been constructed.

## Verification

The project uses Lean `v4.29.1` and Mathlib `v4.29.1` at commit `5e932f97dd25535344f80f9dd8da3aab83df0fe6`. The exact dependencies are recorded in [lake-manifest.json](lake-manifest.json). With [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3 installed, run from the repository root

```sh
lake exe cache get
bash check.sh
```

The first command fetches the Mathlib build cache. Keep the checked-in manifest to reproduce the build. [check.sh](check.sh) builds the library, checks both statements, checks 13 reports from `#print axioms` and runs [Examples.lean](Examples.lean). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Missing reports also fail the check. The [GitHub workflow](.github/workflows/lean.yml) runs these checks on pushes and pull requests.

For a manual check of the main statement and a replay of the project modules with the checker shipped with Lean, run

```sh
lake build
lake env lean -DwarningAsError=true Referee.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v MagicWord
```

The replay covers the `MagicWord` library. The root-level files `Referee.lean`, `EmbeddingCheck.lean` and `Examples.lean` are checked directly by Lean in the script. [Verification output](docs/verification.txt) records a local run.

To check just the effective embedding after fetching the cache, run

```sh
lake build MagicWord.Embedding.Bound
lake env lean -DwarningAsError=true EmbeddingCheck.lean
```

## The algorithm

A word on an alphabet of size $n$ is a list of pairs in `Fin n × Bool`. The second entry is `true` for a positive letter. In the output alphabet `false` denotes $a$ and `true` denotes $b$. The separate Boolean `neg` selects $\varepsilon=-1$ when true. We write $u^v=v^{-1}uv$ and $[u,v]=u^{-1}v^{-1}uv$.

[Construction.lean](MagicWord/Construction.lean) defines `clever`, `uncanny` and `magicWord` as free group elements. The proofs work with any encodable alphabet. The statement for a finite presentation numbers its generators by `Fin n`, allowing $n=0$. Relators are lists, so repetitions and empty words are allowed. There is no test for equality in the presented group.

[Program.lean](MagicWord/Program.lean) gives a total Lean function `Program.algorithm` on the literal input lists. Its result is the input-dependent expression on $I=\mathbb Z/487^2\mathbb Z$. The fixed expressions `letter`, `fixed` and `last` supply the remaining substitutions. The theorem `run_compile` proves agreement in any group, and `expand_algorithm` identifies the expanded output in the free group. Thus the proof also applies to the literal list returned by `Referee.output`.

**Keep the output compact when computing examples.** Construction 5.3 uses the exponent $(2^{243\cdot487^2}-1)/487^2$. Fully expanding the word is infeasible. The two `opaque` constants in [StageII/Words.lean](MagicWord/StageII/Words.lean) have explicit values paired with proofs of their defining equations. This keeps Lean from reducing large powers while checking the proof. `lake env lean Examples.lean` evaluates the compact algorithm on a rank-two presentation and on the empty presentation. It also computes all seventeen reduced relator lengths for a separate embedding example.

## Guide to the proof

[Basic.lean](MagicWord/Basic.lean) gives the conventions, Mathlib's `FreeGroup` and `PresentedGroup`, and the definition of `CentralCover`. [Parsers.lean](MagicWord/Parsers.lean) contains Definitions 4.1, 5.1 and 6.1. [Universal.lean](MagicWord/Universal.lean) gives the corresponding universal properties. Names below are relative to the `MagicWord` namespace.

| Paper | Where to read |
| --- | --- |
| Propositions 3.1 and 3.2 | [Detector](MagicWord/FourWords/Detector.lean), [four words](MagicWord/FourWords/Basic.lean), [wreath products](MagicWord/FourWords/Wreath.lean), [evaluation](MagicWord/FourWords.lean) |
| §4.1 | [Embedding](MagicWord/Embedding/Bound.lean) and the [proof and substitutions](Embedding.md) |
| Definition 4.1 and §§4.2–4.3 | [Symmetry group](MagicWord/StageI/Gamma.lean), [arithmetic](MagicWord/StageI/Arithmetic.lean), [Construction 4.5](MagicWord/StageI/Words.lean), [separation](MagicWord/StageI/Separation.lean), [isolation](MagicWord/StageI/Isolation.lean), [recovery](MagicWord/StageI/Recover.lean), [Lemma 4.8](MagicWord/StageI/Forcing.lean) |
| §4.4 and Theorem 4.2 | [Character](MagicWord/StageI/Character.lean), [model](MagicWord/StageI/Model.lean), [correction](MagicWord/StageI/Correction.lean), [realisation](MagicWord/StageI/Realisation.lean), [`cleverWordTheorem`](MagicWord/Clever.lean) |
| Construction 5.3, Lemma 5.4 and Theorem 5.2 | [Substitution](MagicWord/StageII/Words.lean), [induced map](MagicWord/StageII/Forcing.lean), [amalgam](MagicWord/StageII/Amalgam.lean), [injectivity](MagicWord/StageII/Realisation.lean), [`uncannyWordTheorem`](MagicWord/Uncanny.lean) |
| Construction 6.3 and Proposition 6.4(1) | [Word](MagicWord/StageIII/Construction.lean), [pairs](MagicWord/StageIII/Pairs.lean), [centrality](MagicWord/StageIII/Central.lean), [four conjugates](MagicWord/StageIII/Transfer.lean), [vanishing](MagicWord/StageIII/Vanish.lean) |
| Proposition 6.4(2) | [Central product](MagicWord/StageIII/Product.lean), [model](MagicWord/StageIII/Model.lean), [stable letter](MagicWord/StageIII/Stable.lean), [realisation](MagicWord/StageIII/Realise.lean) |
| §6.4 and Theorem 6.2 | [`CentralCover.twice`](MagicWord/Covers.lean), [`magicWordTheorem`](MagicWord/Theorem.lean), [literal statement](Referee.lean) |

## Comparison with the manuscript

**The input embedding.** The main change is a separate proof of the bound in §4.1. Two substitutions reducing the number of generators enclose a six-generator construction with sixteen auxiliary relations and one product of conjugates of the given relators. Translation and dilation over a prime field separate the factors. The mitosis relations then force each factor to vanish. A permutation representation proves injectivity. This uses neither Boone–Collins nor the two-generator embedding theorem as an assumption.

[`EmbeddingCheck.seventeen`](EmbeddingCheck.lean) gives a list of length 17 and proves that the specified generator words induce an injection with image in the derived subgroup. `EmbeddingCheck.twenty_six` checks the version with nine empty words appended. The proof uses the shorter list. Because the image already lies in the derived subgroup, the same embedding supplies the preliminary enlargement in §6.4. The intermediate theorems `clever_compressed` and `uncanny_compressed` retain the cover of this larger group. The proof restricts to the derived subgroup before pulling back to $G$, as in §6.4.

**Models and quotients.** The formalisation proves the parts of the auxiliary results used here. Proposition 3.1 is specialised to 487 and uses all functions on the input group. The four words in Proposition 3.2 are numbered from zero. In Definition 4.1, `StageI.gamma_iff` proves that positive compositions using inverse doubling give exactly the specified automorphism group. In §4.4 the graph of the weighted character and its zero fibre suffice.

In Lemma 5.4, Mathlib's `SemidirectProduct` and `Monoid.PushoutI` implement the central identification and amalgamation. The square root is realised by permutations on two coordinates. In §6.2 the proof tracks all nine relators through the normal closure. In §6.3 the central product identifies the entire swap-fixed part of the centre and a second copy supplies the cyclic subgroup generated by $\zeta$. The stable letter is adjoined using Mathlib's proved `HNNExtension.of_injective`. This use of an HNN extension is independent of the input embedding.

