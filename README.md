# Three uniform points in a symmetric convex body

**Liuning Peng** · [ORCID 0009-0004-2819-1782](https://orcid.org/0009-0004-2819-1782) · [Open Math Agents PR #386539](https://github.com/lefttosolve2/open-math-agents/pull/386539)

Let $K=-K\subset\mathbb R^d$ be compact and convex with nonempty interior, where $d\ge 1$. Three points can each be uniform on $K$ and still sum to zero almost surely. The construction gives a stronger statement. A single random $d\times 3$ matrix $M$ satisfies

$$
Mu\sim\mathrm{Unif}(K)\qquad\text{for every fixed }u\in S^2.
$$

Choose three unit vectors in a plane at angles $0^\circ$, $120^\circ$ and $240^\circ$. Their sum is zero, so applying the same $M$ gives the required coupling. The dependence between the points is essential.

## Preprint

Liuning Peng, [*Three-column random matrix representations and complete mixability for symmetric convex bodies*](paper/main.pdf) (v2, 28 December 2026). Beyond the Gaussian proof and the spherical construction for polytopes, v2 adds right $O(3)$-invariance and Kronecker covariance $\mathrm{Cov}(Mu,Mv)=(u\cdot v)\Sigma_K$ (yielding irreducible exchangeable couplings for $n=3,4$), the inscribed-ellipsoid support $M(B_2^3)\subseteq K$ a.s., closure and layer-cake extensions to all densities with origin-symmetric convex superlevel sets (including all even log-concave densities) and to normalized products of nonincreasing strip functions, the per-body source-dimension bound with sharpness $m(B_2^d)=d+2$ for Euclidean balls, and classical literature positioning alongside the simultaneous Open Math Agents reduction. The Lean files cover Theorem 1.1(i), Corollary 5.1(i) ($n$-complete mixability for all $n\ge 2$), and the universal cube bound $m\le 3$ in Proposition 5.4(ii); the remaining v2 extensions, Corollary 5.2, and the spherical argument are outside the scope of the Lean files.

[LaTeX source](paper/main.tex) · [Bibliography](paper/refs.bib) · [Citation metadata](CITATION.cff)

## Why three columns work

For a positive definite matrix $Q$, lift the Gaussian $e^{-x^\top Qx}$ to a density on three columns,

$$
G_Q(M)=\pi^{-d}\det(Q)\exp\bigl(-\operatorname{tr}(QMM^\top)\bigr).
$$

Integrating two columns cancels the determinant. Orthogonal invariance gives the same marginal in every unit direction. The difficulty is to keep a mixture of these lifts nonnegative when strip cutoffs have signed exponential expansions. The determinant of $B+t vv^\top$ is affine in $t$. Applying this identity one strip at a time replaces each rate by a nonnegative logarithmic derivative $-h'/h$ and preserves positivity. Dominated convergence passes from the cutoffs to the body. Positive extension and Riesz representation then give a common probability law.

**The source dimension is sharp.** For the cube $[-1,1]^d$, the first row $R$ of any such $d\times m$ matrix has $\|R\|\le 1$ almost surely, by testing a countable dense set of directions. Each coordinate is uniform on $[-1,1]$, so $m/3=\mathbb E\|R\|^2\le 1$. Thus $m\le 3$. The number of coupled copies can still be any integer $n\ge 2$.

Read the [all-directions proof](docs/ALL_DIRECTIONS.md) or the [Gaussian argument in Chinese](docs/GAUSSIAN.md). The [spherical construction](docs/SOLUTION.md) gives a separate mathematical argument.

## What the Lean files prove

| Entry point | Scope |
| --- | --- |
| [OMA submission](proofs/finance-symmetric-body-three-copies.lean) | `FinanceProof.all_dimensions` gives the three-copy result in every finite dimension. `OMA.solution` has exactly the upstream type for $d\ge 5$. |
| [FinanceSolution.lean](lean/FinanceSolution.lean) | Standalone three-copy proof importing only Mathlib. It states the original quantifiers in `FinanceSym3.solution` and prints the axioms of both results. |
| [FinanceDirections.lean](lean/FinanceDirections.lean) | `FinanceDirections.all_directions` gives one law for every direction. `finite_directions` and `three_copies` yield zero-sum couplings. |
| [FinanceSharp.lean](lean/FinanceSharp.lean) | Imports `FinanceDirections`. Theorems `FinanceSharp.sharp` and `FinanceSharp.all_counts` prove cube optimality and the extension to all copy counts. |

The grid, orbit and simplex certificates in [data](data/) are exploratory examples. None is needed by the main Lean proofs.

## Verification

To reproduce the preprint from the repository root, run the following commands with pdfLaTeX and BibTeX. The build uses a temporary directory so it leaves the checked-in PDF and the source tree untouched.

```sh
paper_work=$(mktemp -d) &&
cp paper/main.tex paper/refs.bib "$paper_work/" &&
(
  cd "$paper_work" || exit 1
  pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
    bibtex main &&
    pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
    pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
    printf 'Built %s/main.pdf\n' "$paper_work"
)
```

From the repository root, check the distribution with `shasum -a 256 -c SHA256SUMS.txt`. With Lean 4.33.1 and the pinned Mathlib environment already on the search path, check the standalone proof in a scratch directory.

```sh
work=$(mktemp -d)
cp lean/FinanceSolution.lean "$work/"
(
  cd "$work" || exit 1
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o FinanceSolution.olean FinanceSolution.lean &&
    leanchecker FinanceSolution
)
```

See the [verification guide](docs/REPRODUCE.md) for dependencies, the two-file extension, OMA staging, and the Python certificate checks.

The [submitted proof](https://github.com/lefttosolve2/open-math-agents/pull/386539/files) has SHA-256 `b047a47d4c53718b853af18e656e5171db544afb8e40e9c113167a846632722a`. The recorded local WSL2 run passed upstream staging, both lint modes, strict Lean compilation and `leanchecker FinancePR`. The reported axioms of `OMA.solution` were `[propext, Classical.choice, Quot.sound]`. The linked PR records upstream review separately. No claim of publication priority or independent peer review is made.

## Sources and related work

- T. Boulden posed Open Problem 10.4 in [Complete Mixability of Uniform Distributions on Centrally Symmetric Convex Bodies, Zenodo 25053084](https://doi.org/10.5281/zenodo.25053084). His [planar result, Zenodo 25027076](https://doi.org/10.5281/zenodo.25027076) covers three copies in dimension two.
- The [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/b9f934d8552fbcaed3e6e12e82a1b1f5b600d5dc/statements/finance-symmetric-body-three-copies.lean) credits [@nlhoahiep](https://github.com/nlhoahiep) for the formal problem.
- J. Kulhia gives explicit constructions for several families of distributions and convex bodies in [Zenodo 25421222](https://doi.org/10.5281/zenodo.25421222). Y. Shmalo proves a linear-in-dimension copy bound for general convex bodies in [Zenodo 25308811](https://doi.org/10.5281/zenodo.25308811).
- R. Wang, [Current Open Questions in Complete Mixability, arXiv:1411.6190](https://arxiv.org/abs/1411.6190), Open Problem 5, concerns general convex bodies and the $d+1$ threshold. The three-copy result here assumes central symmetry. Earlier foundational work includes N. Gaffke and L. Rüschendorf ([1981](https://doi.org/10.1080/02331938108842712)), H. G. Kellerer ([1984](https://doi.org/10.1007/BF00532047)), G. Puccetti, B. Wang and R. Wang ([2012](https://doi.org/10.1239/jap/1339878796)), and B. Wang and R. Wang ([2016](https://doi.org/10.1287/moor.2015.0755)).
- A simultaneous Open Math Agents reduction by `@JasonZhu314` ([PR #385649](https://github.com/lefttosolve2/open-math-agents/pull/385649)) applies Lin, Liu and Xiong ([arXiv:2608.05621](https://arxiv.org/abs/2608.05621), Theorem 3.3) to product bodies $K^N$, with `H2` ([PR #386077](https://github.com/lefttosolve2/open-math-agents/pull/386077)) and `H3` ([PR #386153](https://github.com/lefttosolve2/open-math-agents/pull/386153)) formalized by `@chrisneeley` and `H1` unformalized there as of 28 December 2026. The proofs here do not depend on those files or on Lin, Liu and Xiong.
- For the inclusion–exclusion identity underlying the spherical route, credit K. Mészáros and A. Postnikov, [Branched polymers and hyperplane arrangements, Theorem 1, arXiv:0909.4547](https://arxiv.org/abs/0909.4547), and T. Helmuth, [Dimensional reduction for generalized continuum polymers, Corollary 13, arXiv:1605.09093](https://arxiv.org/abs/1605.09093). The spherical note derives the probability identity directly. The Lean submission uses the Gaussian route.
- The cube bound uses the second-moment obstruction for spherical copulas in M. D. Perlman and J. A. Wellner, [Proposition 2.2](https://doi.org/10.3390/sym3030574).

## Authorship and license

AI assistants contributed to mathematical exploration, proof development, Lean formalization, verification scripts and exposition. Original code and notes are available under the [MIT License](LICENSE). The contribution to Open Math Agents is also submitted under that project's [Apache 2.0 terms](https://github.com/lefttosolve2/open-math-agents/blob/b9f934d8552fbcaed3e6e12e82a1b1f5b600d5dc/CONTRIBUTING.md).
