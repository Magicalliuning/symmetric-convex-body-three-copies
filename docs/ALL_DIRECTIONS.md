# A common three-column representation for uniform measures on symmetric convex bodies

*Mathematical note · 27 December 2026*

**Abstract.** Let $K$ be a centrally symmetric convex body with centre the origin. We construct a random linear map $M$ from $\mathbb R^3$ to the ambient space of $K$ such that $Mu$ is uniform on $K$ for every fixed unit vector $u$. This gives a zero-sum coupling of three uniform copies in every dimension. The essential identity extends a Gaussian in one column to a density in three columns. Its determinant factor is affine in each rank-one perturbation, so the extension stays positive for products of decreasing exponential sums with signed coefficients. Three is the largest possible dimension of the source space for such a universal representation.

## 1. Statement

Write $\nu_K$ for normalized Lebesgue measure on a compact convex set $K\subset\mathbb R^d$ with nonempty interior and $K=-K$. The three-copy question in dimension $d\ge5$ is [Open Problem 10.4 of Boulden](https://doi.org/10.5281/zenodo.25053084), also recorded in the [formal problem statement](https://github.com/lefttosolve2/open-math-agents/blob/c578c6645fdc8dc185b607370344e78aa9421956/statements/finance-symmetric-body-three-copies.lean). The [proposal](https://github.com/lefttosolve2/open-math-agents/blob/c578c6645fdc8dc185b607370344e78aa9421956/content/proposals/finance-symmetric-body-three-copies.json) describes the weighted planar reduction and its obstruction. We work directly in the ambient dimension.

**Theorem.** For every $d\ge1$ and every such $K$, there exists a single probability measure $\mu$ on $\mathbb R^{d\times3}$ satisfying
\[
     (M\mapsto Mu)_\#\mu=\nu_K \quad \text{for all }u\in S^2.
\]

Indeed, the unit vectors
\[
 e_1,\qquad -\tfrac12 e_1+\tfrac{\sqrt3}2 e_2,\qquad
 -\tfrac12 e_1-\tfrac{\sqrt3}2 e_2
\]
sum to zero. Applying the same $M$ gives the desired three points with a pointwise zero sum. More generally, the vertices of any regular $n$-gon on an equator give $n$ uniform copies with zero sum for $n\ge3$. Antipodal directions work for $n=2$.

## 2. A positivity principle for Gaussian tests

For $Q$ real symmetric positive definite, set
\[
 g_Q(x)=\exp(-x^\top Qx),\qquad
 G_Q(M)=\pi^{-d}\det(Q)\exp[-\operatorname{tr}(QMM^\top)] .
\]
Integrating the last two columns of $G_Q$ leaves $g_Q$, since each of those integrals contributes $\pi^{d/2}(\det Q)^{-1/2}$. Both the matrix density and Lebesgue measure are invariant under right orthogonal transformations. Hence for every bounded Borel function $f$ and unit vector $u$,
\[
 \int f(Mu)G_Q(M)\,dM=\int f(x)g_Q(x)\,dx. \tag{1}
\]

**Lemma.** Suppose $F$ on $\mathbb R^d$ and $H$ on $\mathbb R^{d\times3}$ are bounded real Borel functions such that
\[
 \int H G_Q\,dM=\int F g_Q\,dx \qquad(Q>0). \tag{2}
\]
If $H\ge0$ everywhere, then $\int_K F\,dx\ge0$.

*Proof.* Fix $\epsilon>0$ and a finite family of vectors $v_j$. Use for each $j$ a positive nonincreasing function on $[0,\infty)$ of the form
\[
 h_j(t)=\sum_k c_{jk}e^{-\lambda_{jk}t}, \qquad \lambda_{jk}\ge0 .
\]
The sum is finite. No sign assumption on $c_{jk}$ is needed. Put $s_j=v_j^\top MM^\top v_j$. Then
\[
\begin{aligned}
 &\int F(x)e^{-\epsilon\|x\|^2}
                   \prod_j h_j((v_j^\top x)^2)\,dx\\
 &=\pi^{-d}\int H(M)e^{-\epsilon\operatorname{tr}(MM^\top)}
 \prod_j h_j(s_j)
 \det\!\left(\epsilon I+\sum_j\frac{-h_j'(s_j)}{h_j(s_j)}v_jv_j^\top\right)dM
 \ \ge 0 . \tag{3}
\end{aligned}
\]

To verify (3), expand the left side and use (2) with
$Q=\epsilon I+\sum_j\lambda_{jk_j}v_jv_j^\top$ for each term.
Each integral is absolutely convergent. For fixed $M$ the remaining determinant is affine in each rate separately, since any term selecting two columns from the same rank-one increment vanishes by column dependence. For affine $P$, the identity
\[
 \sum_k c_{jk} e^{-\lambda_{jk}s}P(\lambda_{jk})
 = h_j(s)\,P\!\left(-h'_j(s)/h_j(s)\right)
\]
follows by testing $P(t)=1,t$. Apply it in every variable. All the resulting ratios are nonnegative, so the matrix inside the determinant is positive definite. This proves the identity and the sign.

For $n\ge1$ take
\[
 N_n=1+\lceil e^{n^2+n}\rceil,\qquad
 h_n(t)=1-(1-e^{-n^2t})^{N_n}.
\]
These admissible functions lie in $(0,1]$. For $0\le t\le1$,
$1-h_n(t)\le\exp(-N_ne^{-n^2t})\le\exp(-e^n)$.
For $t>1$,
$h_n(t)\le N_ne^{-n^2t}\le3\exp(n-n^2(t-1))\to0$.
Consequently $h_n$ tends pointwise to the indicator of $[0,1]$, including the endpoint.

Use this same cutoff in each factor of (3). Dominated convergence with bound $\|F\|_\infty e^{-\epsilon\|x\|^2}$ gives
\[
   \int_{P} F(x)e^{-\epsilon\|x\|^2}\,dx\ge0,
   \qquad P=\bigcap_j\{x:|v_j^\top x|\le1\}.
\]
The finite intersection $P$ can be unbounded. Every point outside $K$ is strictly separated from $K$ by a linear functional. Symmetry and $0\in K$ give a separating strip of the displayed form after scaling. Its open complement contains the given point. Second countability gives a countable subcover of $K^c$ by these complements. Taking successive finite intersections and using the same integrable bound gives the inequality on $K$. Finally let $\epsilon\downarrow0$, now using boundedness of $F$ and finite volume of $K$. This proves the lemma. $\square$

## 3. One probability measure for all directions

Let $T=K\times K\times K$ be the compact space of three-column matrices with columns in $K$. On $T$ take the real linear space of restrictions of functions
\[
    H(M)=\sum_{i=1}^m f_i(Mu_i),
    \qquad u_i\in S^2,\quad f_i\in C_b(\mathbb R^d,\mathbb R).
\]
The proposed functional on this space is
\[
    L(H|_T)=\int F\,d\nu_K,\qquad F(x)=\sum_{i=1}^m f_i(x).
\]

Suppose $H\ge0$ on $T$. Set $C=\sum_i\|f_i\|_\infty$ and $J=C\mathbf 1_{K^c}$. If a matrix lies outside $T$, at least one of its three columns is outside $K$. It follows that
\[
 \widetilde H(M)=H(M)+\sum_{\ell=1}^3 J(Me_\ell)\ge0
\]
on the entire matrix space. By (1), the pair $\widetilde H,\widetilde F=F+3J$ satisfies (2). The lemma gives $\int_K F=\int_K\widetilde F\ge0$.

In particular, applying this argument to both signs when $H|_T=0$ proves that $L$ is independent of the representation. It is positive and sends the constant one to one, hence has norm one. The real Hahn–Banach theorem gives a norm-one extension to $C(T)$. That extension is positive, since $0\le h\le1$ implies $\|1-h\|_\infty\le1$. The Riesz representation theorem now supplies a probability on $T$. Testing with one summand proves the required marginal identity for every unit direction, all for this single probability. $\square$

## 4. Sharpness of the source dimension

For the cube $K=[-1,1]^d$, suppose a random $d\times m$ matrix has the same uniform projection property for every unit vector of $\mathbb R^m$. Let $R$ be its first row. A countable dense set of directions gives $|R\cdot u|\le1$ simultaneously with probability one, and continuity then gives $\|R\|\le1$ almost surely. Each coordinate of $R$ is uniform on $[-1,1]$, so
\[
  m/3=\mathbb E\|R\|^2\le1.
\]
Thus $m\le3$. This bound concerns the dimension of the parameter sphere's ambient space. The number of coupled copies can be arbitrarily large.

## Context

The argument uses no low-dimensional mixability theorem. For background see [Wang's survey](https://arxiv.org/abs/1411.6190), [Boulden on the planar case](https://doi.org/10.5281/zenodo.25027076), [Boulden on centrally symmetric bodies](https://doi.org/10.5281/zenodo.25053084), and the [original problem proposal](https://github.com/lefttosolve2/open-math-agents/blob/c578c6645fdc8dc185b607370344e78aa9421956/content/proposals/finance-symmetric-body-three-copies.json). See also [Shmalo, Zenodo 25308811](https://doi.org/10.5281/zenodo.25308811). No claim of publication priority is made.
