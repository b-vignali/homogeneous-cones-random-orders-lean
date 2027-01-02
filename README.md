# Characterizing homogeneous cones by random orders on one interval

[**Paper on Zenodo**](https://doi.org/10.5281/zenodo.25661483) · [Lean statements](#the-theorems) · [Check the proofs](#check-it) · [BibTeX](https://b-vignali.github.io/homogeneous-cones.html#cite) · [All papers](https://b-vignali.github.io/)

This Lean 4 project proves Conjecture 1 of S. Kaneko, *Box-space sprinklings, sequential growth and the Lorentz cone* (2026), [doi:10.5281/zenodo.23146498](https://doi.org/10.5281/zenodo.23146498). It accompanies B. Vignali, *Characterizing homogeneous cones by random orders on one interval* (2026), [doi:10.5281/zenodo.25661483](https://doi.org/10.5281/zenodo.25661483). Theorem numbers below are those of this article.

## The result

Let $K\subset\mathbb R^m$, $m\ge1$, be a closed convex cone with nonempty interior that contains no line. Write $x<y$ if $y-x$ is an interior point of $K$, and $I(x,y)=\{z:x<z<y\}$. For the cone of special relativity, $I(x,y)$ is a causal diamond. Independent uniform points in an interval form a random partial order. Fix an interior point $e$, and let $P_n$ be the law of the order of $n$ points of $I(0,e)$.

*Future-side factorization* at rank $n$ says that $P_{n+1}(\hat0\oplus R)=c_nP_n(R)$ for every order $R$ of $n$ points, where $\hat0\oplus R$ has one more point, below all the others. In words: conditionally on one point being below all the others, the order of the others has the law $P_n$.

The cone is *homogeneous* if its linear automorphisms act transitively on its interior. Kaneko proved that homogeneous cones satisfy factorization at every rank and conjectured the converse. The converse is proved here, and infinitely many ranks are enough.

## The theorems

`Challenge.lean` contains all the definitions and the eight statements, and imports Mathlib only. `Solution.lean` proves them from the library `Kaneko`. All names are in the namespace `Kaneko`.

| Lean theorem | Article | What is proved |
| --- | --- | --- |
| `kaneko_conjecture` | Conjecture 1.2 | Factorization at every rank $n\ge1$ implies that $K$ is homogeneous |
| `homogeneous_tfae_factor` | Theorem 1.3 | $K$ is homogeneous ⇔ factorization at every rank ⇔ factorization at infinitely many ranks |
| `homogeneous_tfae_pastFactor` | Remark 5.1 | Past-side version of Theorem 1.3: the same when the additional point is above all the others |
| `affineEquiv_of_same_law` | Theorem 1.4 | If the random orders of two intervals, for two cones, have the same law for every $n$, then the dimensions are equal and an affine bijection maps one interval onto the other, and its linear part maps one cone onto the other |
| `affine_of_order_isomorphism` | Theorem 1.5 | A bijection between open intervals that preserves $<$ in both directions and multiplies the volumes of intervals by a constant is affine |
| `homogeneous_iff_intervals_same_law` | Corollary 1.6 | $K$ is homogeneous if and only if the random orders of all its open intervals have the same law |
| `factor_threshold`, `not_factor_of_law_ne` | Proposition 5.2 | If $K$ is not homogeneous, factorization fails at every rank $n\ge2k$, with one $k$ for all $e$; any $k$ works for which the laws of $k$ points differ in two open intervals |

The implication from homogeneity to factorization and the general strategy of the proof are due to Kaneko.

## Earlier work

Kaneko (p. 12 of his paper) outlined a strategy for the conjecture and named two missing steps: to pass from equality of laws to an order isomorphism, and to prove that a measure-preserving order isomorphism between intervals of cones is affine. Section 4 of the article supplies the first step and Theorem 1.5 the second.

Under suitable hypotheses, and often up to null sets, the law of a random order determines the underlying space: see S. Janson, *Poset limits and exchangeable random posets*, Combinatorica 31 (2011), 529–563, and, for Lorentzian manifolds, M. Braun, *Spacetime reconstruction by order and number*, [arXiv:2507.01907](https://arxiv.org/abs/2507.01907). Order isomorphisms of whole cones are affine under conditions on the extreme rays, by results of Alexandrov, Zeeman, Rothaus, Noll and Schäffer, and others; see B. Lemmens, O. van Gaans and H. van Imhoff, *On the linearity of order-isomorphisms*, Canad. J. Math. 73 (2021), 399–416. On bounded intervals this can fail, so a condition such as the one on the volume is needed. Box-spaces, which motivate Kaneko's definition, were introduced by B. Bollobás and G. Brightwell, *Box-spaces and random partial orders*, Trans. Amer. Math. Soc. 324 (1991), 59–72. The article gives full references.

## How to read the statements

* The space `E` is any finite-dimensional real inner product space with its Lebesgue measure `volume`, for instance `EuclideanSpace ℝ (Fin m)`. The hypothesis `finrank ℝ E ≠ 0` is $m\ge1$.
* `IsCone K`: `K` is a closed convex cone with nonempty interior that contains no line. `Homogeneous K`: the linear bijections $g$ with $g(K)=K$ act transitively on the interior of $K$.
* `orderProb K x y n R` is the probability that $n$ independent uniform points $p_0,\dots,p_{n-1}$ of $I(x,y)$ satisfy $p_i<p_j\iff R(i,j)$ for all $i,j$. For $x<y$ and $m\ge1$, when $R$ runs through the strict partial orders on $n$ labels, these numbers are the law of the random order. For other relations they are 0.
* `Factor K e n` is factorization at rank `n`, and `PastFactor K e n` is the same with the new point above the others. The constant is a nonnegative real number. If a real constant satisfies the identity, it is nonnegative, so nothing is lost.
* `addBot R` is $\hat0\oplus R$, and the new point has the label 0. The law of the points is exchangeable, so the choice of the label does not matter.
* `IsAffineEquiv K K' x y x' y' A`: `A` is an affine bijection with $A(x)=x'$, $A(y)=y'$, $A(I(x,y))=I(x',y')$, and its linear part maps $K$ onto $K'$.
* In `affine_of_order_isomorphism`, the volume condition is only required for intervals, and $\varphi$ is not assumed continuous. The constant is any real number; the other hypotheses make it positive. The map is given by a function on the whole space, but only its values on the interval matter.
* `kaneko_conjecture` has no hypothesis on the dimension. In dimension 0 the statement is trivially true, but `Lt` is not a strict order there, and the probabilistic reading does not apply. Equality of laws includes the trivial rank $n=0$.

`Kaneko/Tests.lean` checks that the definitions are not vacuous: the half-line is a cone and satisfies factorization at every rank, and the probabilities of all relations on $n$ labels add up to one.

Section 6 of the article (the cone over a square, with Proposition 6.1 and its exact computations) is not formalized. The rank-by-rank equivalence of the two factorizations (Remark 5.1) is proved in the library as `Kaneko.pastFactor_iff`, in `Kaneko/Past.lean`.

## The proof

Let $v(z)$ be the probability that a uniform point of $I(0,e)$ lies above $z$. For each $k$, choose a rank $n\ge2k$ at which factorization holds. Conditioning on the position $z$ of the point that is to be the lowest then gives the first two moments, for the weight $v(z)^n$, of the probability that $k$ points of $I(z,e)$ have a given order. The weighted variance is zero for every order of $k$ points and every $k$. This gives equality of laws for almost every $z$, and a further argument extends it to every $z$, so all the intervals $I(z,e)$ have the same law. By Theorem 1.4, a linear automorphism of $K$ maps $e$ to $e-z$, and $K$ is homogeneous.

For Theorem 1.4, take in the two intervals two dense sequences with the same order relations whose empirical measures converge to the uniform laws. Matching them defines an order isomorphism, and equal frequencies of visits to subintervals show that it multiplies the volumes of intervals by a constant. For Theorem 1.5, the function $L(q-p)=(\mathrm{vol}\,I(p,q))^{1/m}$ satisfies a reversed triangle inequality, by the Brunn–Minkowski inequality, with equality only along straight lines. So the isomorphism is affine along increasing segments, hence affine.

| Files | Content |
| --- | --- |
| `Kaneko/Defs.lean` | The definitions, with the same text as in `Challenge.lean` |
| `Kaneko/Cone.lean` | Section 2: the function $L$ (Lemma 2.1) |
| `Kaneko/Rigid.lean` | Section 3: Theorem 1.5 |
| `Kaneko/Match.lean`, `Kaneko/Law.lean` | Section 4: Theorem 1.4 |
| `Kaneko/Main.lean`, `Kaneko/Final.lean` | Section 5: Theorem 1.3, Corollary 1.6 and Proposition 5.2 |
| `Kaneko/Past.lean`, `Kaneko/Affine.lean` | Remark 5.1; affine form of Theorems 1.4 and 1.5 |
| `Kaneko/Tests.lean` | Tests of the definitions |

In Section 5, the article passes from almost every $z$ to every $z$ by continuity; the library uses monotonicity instead.

## Check it

Lean 4.38.0-rc2, with the revisions of Mathlib and Tau Ceti fixed in `lake-manifest.json`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The eight `sorry` are the statements of `Challenge.lean`, whose proofs are in `Solution.lean`.

```sh
lake exe cache get
lake build
```

The Brunn–Minkowski inequality for convex bodies and its equality case come from [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (Apache 2.0). They are used in the proofs only, not in the statements.

## Authorship and licence

Author: Benoit Vignali (independent researcher, France), [ORCID 0009-0007-3541-4077](https://orcid.org/0009-0007-3541-4077). The proofs, the Lean code and this documentation were produced with an AI system (Claude Opus 5.6, Anthropic) under the author's direction. A second AI system (ChatGPT, OpenAI) checked the proofs of the article and compared the statements of `Challenge.lean` with it. No human specialist has reviewed this work.

Licence: Apache 2.0.
