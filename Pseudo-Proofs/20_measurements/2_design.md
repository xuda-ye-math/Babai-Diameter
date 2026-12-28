---
namespace: 20_measurements/2_design
imports:
  - 1_translates.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../19_caps/1_windows.md
---

# A convex choice of the sampling matrices

We use the short model, its scales and the sampling parameters<sup>[detection_data](../19_caps/1_windows.md#19_caps/1_windows::def::detection_data), [windows](../19_caps/1_windows.md#19_caps/1_windows::def::windows), [sampling_scale](1_translates.md#20_measurements/1_translates::def::sampling_scale)</sup>. Matrix norms are unnormalized<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)</sup>. The following optimization uses a geometric average of powers. Actual group words will only be needed for the fixed length $N$ in [local_law](1_translates.md#20_measurements/1_translates::lem::local_law).

---

<a id="20_measurements/2_design::def::geometry"></a>`def::geometry` << [20_measurements/1_translates::def::sampling_scale](1_translates.md#20_measurements/1_translates::def::sampling_scale)

**Definition (Blocks and rectangles).**
Let $H=\mathbb C^d$ and $\mathscr H=H\otimes\bar H$, identified with matrix vectors by $u\otimes\bar v\leftrightarrow uv^*$. Use $\operatorname{tr}$ on $H$, $\operatorname{Tr}$ on $\mathscr H$, and partial traces specified on simple tensors by $\operatorname{Tr}_2(A\otimes B)=(\operatorname{tr}B)A$ and $\operatorname{Tr}_1(A\otimes B)=(\operatorname{tr}A)B$. Write $|Y\rangle\langle Y|$ for a matrix vector's outer product and $\widehat U=U\otimes\bar U$, which acts by $Y\mapsto UYU^*$.

Take two families of projections $P_a,Q_b$ on $H$, mutually orthogonal within each family, and a bipartite graph $\mathcal R$ on their indices. Each rank and each degree is at most $r_b\le e^{C_bW}$ with $C_b$ fixed. Set $\Pi=\sum_a P_a$. Either family may be empty. Fix $C_D,C_t,C_h\ge1$ and put

$$
        D_*=e^{C_D W},\quad B_*=D_*^2,\quad \tau=e^{-C_t W},
          \quad p=\lceil\mathcal H/W\rceil,\quad \alpha=e^{C_\alpha\mathcal H}
$$

with another fixed constant $C_\alpha\ge1$. A feasible matrix satisfies $V=V\Pi$, $\|V\|\le D_*$. For $D_a(V)=VP_aV^*$ define two operators

$$
  \mathcal E(V)=\sum_a |D_a(V)\rangle\langle D_a(V)|,\qquad
  \mathcal J(V)=\sum_{(a,b)\in\mathcal R}D_a(V)\otimes\overline{Q_b}.
$$

For $T_0\ge0$ on $\mathscr H$ put
$\mathfrak b(T_0)=\max(\|T_0\|,\|\operatorname{Tr}_1 T_0\|,\|\operatorname{Tr}_2 T_0\|)$.

---

<a id="20_measurements/2_design::def::design"></a>`def::design` << [def::geometry](#20_measurements/2_design::def::geometry)

**Definition (The objective).**
Choose the common radius in [local_law](1_translates.md#20_measurements/1_translates::lem::local_law) for $C_h$ and $C_l=5C_t$. Given laws $\mu_i$ on this ball put $U=\pi(g)^*\pi(h)$ with independent $g,h$ of law $\mu_i$ and define on operators on $\mathscr H$

$$
 \mathcal P_i(T_0)=\mathbb E\widehat U T_0\widehat U^*,\qquad
 \mathcal G_i=z\sum_{m\ge0}(1-z)^m\mathcal P_i^m,\qquad z=1/N.
$$

With $\mathcal B$ ranging over the two operators $\mathcal E,\mathcal J$ define

$$
 R_{i,\mathcal B}(V)=\mathcal G_i(\mathcal B(V)),\qquad
 \Phi_j(V)=\|V-\Pi\|_2^2+
            \frac{\alpha}{2p}\sum_{i\le j,\mathcal B}\operatorname{Tr}
                                             R_{i,\mathcal B}(V)^p .
$$

---

<a id="20_measurements/2_design::lem::convex"></a>`lem::convex` << [def::design](#20_measurements/2_design::def::design)

**Lemma (Convexity and marginal bounds).**
The two operators $\mathcal B(V)$ are positive semidefinite with $\mathfrak b(\mathcal B(V))\le e^{O(W)}$ and trace $\le d e^{O(W)}$, uniformly on the feasible set. The same holds for $R_{i,\mathcal B}$. The constants in these bounds depend only on $C_D,C_b$. The objective after subtraction of $\|V-\Pi\|_2^2$ is convex over real lines.

**Proof.**
For $\mathcal E$ factor out $V\otimes\bar V$ and its adjoint, leaving a sum of outer products of orthogonal vectors $P_a$ of squared norms at most $r_b$. The partial traces are $\sum_a D_a^2$ and its conjugate, bounded in norm by $D_*^4$ because $\sum_a D_a\le D_*^2 I$. For $\mathcal J$ factor out $V\otimes I$ and its adjoint, leaving a projection.

Its first-space marginal is $\sum_{a,b\sim a}\operatorname{rank}(Q_b)D_a$, bounded by $r_b^2D_*^2I$. The other is $\sum_{a,b\sim a}\operatorname{tr}(D_a)\overline{Q_b}$ with the same bound. Partial trace gives the trace bounds. Unitary averages preserve all these bounds and positivity.

The map $\mathcal P_i$ is a positive self-adjoint contraction in Hilbert–Schmidt inner product. Indeed it equals $\mathcal U^*\mathcal U$ with $\mathcal U$ the mean action $T_0\mapsto\widehat{\pi(g)}T_0\widehat{\pi(g)}^*$. Thus $\mathcal G_i$ is self-adjoint.

As a map on matrix vectors $\mathcal E(V)$ sends positive semidefinite matrices to positive semidefinite matrices. This property is preserved by $\mathcal G_i$, since each summand is an average of conjugations of the map by unitary conjugations, and is also preserved by composition.

Along a real line write $R=R_{i,\mathcal B}(V)$. The second derivative of $\operatorname{Tr} R^p$ is

$$
       p\sum_{k=0}^{p-2}\operatorname{Tr}(R^k R' R^{p-2-k}R')
                   +p\operatorname{Tr}(R^{p-1}R'').
$$

Each term of the sum is a squared norm before multiplication by $p$. For $\mathcal J$, $R''$ is positive semidefinite, since $D_a''=2V' P_a(V')^*$. For $\mathcal E$ write $S=\mathcal G_i(R^{p-1})$, moving the average to the other side of the trace. Then $S$ is positive semidefinite and preserves positive semidefinite matrices. We have

$$
       \operatorname{Tr}(R^{p-1}R'')
          =2\sum_a \big(\langle D_a',S D_a'\rangle+
                          \operatorname{Re}\langle D_a'',S D_a\rangle\big)
                     \ge0 .
$$

Here the first summand uses operator positivity and the second uses positivity of both matrices in the inner product. This proves convexity. $\blacksquare$

---

<a id="20_measurements/2_design::def::optimum"></a>`def::optimum` << [def::design](#20_measurements/2_design::def::design)

**Definition (Recursive choice of laws).**
Set $V^{(0)}=\Pi$. At step $i$ use [local_law](1_translates.md#20_measurements/1_translates::lem::local_law) with $M=V^{(i-1)}(V^{(i-1)})^*/B_*$ to choose $\mu_i$. Take $V^{(i)}$ minimizing $\Phi_i$ on the feasible set. This exists by compactness and is unique by [convex](#20_measurements/2_design::lem::convex). Stop at the first $j$ with

$$
                \|V^{(j)}-V^{(j-1)}\|_2\le\tau^4\sqrt d .
$$

Write $V=V^{(j)}$, $M=VV^*/B_*$, $D_a=D_a(V)$ and abbreviate $R_{i,\mathcal B}(V)$ by $R_{i,\mathcal B}$. The final law means $\mu_j$.

---

<a id="20_measurements/2_design::lem::stopping"></a>`lem::stopping` << [def::optimum](#20_measurements/2_design::def::optimum)

**Lemma (Concentration at the last step).**
We have $j\le2\tau^{-8}$. For $G$ sampled from the final law as in [sampling](1_translates.md#20_measurements/1_translates::lem::sampling),

$$
       GMG^*=Q+Y+Z,\qquad Q=\mathbb E GMG^*,\qquad
                     \mathbb E\|Z\|_2^2\le25\tau^8 d ,
$$

where $Y$ is centered and for every matrix $D_1$,

$$
       \mathbb E\exp(\operatorname{Re}\operatorname{tr}(D_1^*Y))
                     \le\exp(e^{O(W)}\|D_1\|_2^2/2).
$$

One may replace $V$ in $M$ by its restriction to a union of blocks omitting total rank at most $\tau^8d$, with the mean adjusted and the bound for the remainder enlarged to $64\tau^8d$. The exponential moment constant is independent of $C_\alpha$.

**Proof.**
By [convex](#20_measurements/2_design::lem::convex), at a minimizer $V^{(i-1)}$ the value of $\Phi_{i-1}$ at any feasible point exceeds its minimum by at least the squared distance to the minimizer. Indeed the first directional derivative towards that point is nonnegative and the quadratic term contributes the squared distance beyond the tangent.

Since the added terms of $\Phi_i$ are nonnegative, each unsuccessful step increases the minimum by more than $\tau^8 d$. All minima are at most $d$ by comparison with zero.

The normalized matrices $M$ of two consecutive final steps differ by at most $2\tau^4\sqrt d$ in Hilbert–Schmidt norm, using $D_*\ge1$. The contraction from the preceding step has the asserted concentration by [local_law](1_translates.md#20_measurements/1_translates::lem::local_law), with remainder of root mean square at most $\tau^5\sqrt d$.

Change the matrix and its mean, costing at most $4\tau^4\sqrt d$. Deleting input blocks subtracts from $M$ a positive contraction of rank at most $\tau^8d$, with the further change to the centered variable at most $2\tau^4\sqrt d$. These changes affect only the remainder. $\blacksquare$

---

<a id="20_measurements/2_design::lem::tail"></a>`lem::tail` << [def::optimum](#20_measurements/2_design::def::optimum)

**Lemma (The geometric and fixed length averages).**
Fix $C_\theta\ge1$ and set $\theta=e^{-C_\theta W}$. For $C_\alpha$ sufficiently large in terms of $C_D,C_b,C_\theta$, there are projections $J_{\mathcal B}$ on $\mathscr H$ of rank at most

$$
                         m_*=d\exp(-C_\alpha\mathcal H/2)
$$

such that

$$
       \mathbb E_G\widehat G\,\mathcal B(V)\,\widehat G^*
                    \le 2\theta I+e^{O(W)} J_{\mathcal B}
                    \qquad(\mathcal B=\mathcal E,\mathcal J).
$$

Here $G$ uses the final law. The right coefficient depends only on $C_D,C_b$. The inequality continues to hold on deleting any input blocks from $V$.

**Proof.**
Write $T_0=\mathcal B(V)$, $\mathcal P=\mathcal P_j$, $R=R_{j,\mathcal B}$, and $b_*=e^{O(W)}\ge1$ for the bound on $\|T_0\|$ in [convex](#20_measurements/2_design::lem::convex). The left side is $\mathcal P^N(T_0)$. We first compare this operator with nearby integer powers.

On $1/2\le s\le3/2$ approximate $\mathcal P^{Ns}(T_0)$ by an operator-valued polynomial $B(s)$ of degree $m=\lceil200K\rceil$. For each eigenvalue $0<x\le1$ of the map $\mathcal P$ expand $x^{Ns}$ at $s=1$ to degree $m$.

Its modulus on $|s-1|=3/4$ is at most one, so the Taylor remainder on the real interval is $\le3(2/3)^{m+1}$. Use zero for $x=0$. The spectral theorem on the Hilbert space of operators and $\|T_0\|_2\le d b_*$ bound the approximation error in operator norm by $e^{-20K}$.

On this interval $\sup_s\|B'(s)\|\ll m^3\sup_s\|B(s)\|$. In fact for a scalar matrix coefficient use the finite cosine expansion after $s=1+\tfrac12\cos u$. Orthogonality bounds each cosine coefficient by twice the supremum and $|\sin(hu)|\le h|\sin u|$ bounds the derivative in $s$ of its $h$th cosine by $2h^2$.

Take the supremum over unit test vectors. On the grid $Ns\in\mathbb Z$ the original operator has norm at most $b_*$ since it is an average of unitary conjugates. The mesh $1/N=o(m^{-3})$ therefore gives $\sup_s\|B(s)\|\le2b_*$. For every integer $h$ with $0\le h-N\le c\theta N/(K^3b_*)$, $c>0$ sufficiently small,

$$
          \mathcal P^h(T_0)\ge\mathcal P^N(T_0)-\theta I .
$$

The geometric weights on these integers sum to at least a constant times $\theta/(K^3 b_*)$, and all other terms are positive. Hence

$$
             \mathcal P^N(T_0)\le\theta I+C' K^3 b_*\theta^{-1}R.
$$

By the objective at zero, $\operatorname{Tr} R^p\le2p d/\alpha$. The dimension of the spectral subspace of $\mathcal P^N(T_0)$ above $2\theta$ is at most

$$
       (C' K^3 b_* \theta^{-2})^p\, 2p d/\alpha\le m_*
$$

by the min-max principle, using $pW=(1+o(1))\mathcal H$ and $\log K=o(W)$. Take that subspace as $J_{\mathcal B}$. Since $\|\mathcal P^N(T_0)\|\le b_*$ this proves the claim. Deleting blocks removes positive summands in either expression before averaging. $\blacksquare$
