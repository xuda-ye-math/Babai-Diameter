---
namespace: 10_rank/5_compression
imports:
  - 1_slopes.md
  - 2_middle.md
  - 4_iteration.md
---

# Low rank for products of short conjugates

A common flag gives a bound for many products while charging its two ends only once. We first check the word lengths and errors in that final calculation. All ranks are over the given field.

---

<a id="10_rank/5_compression::lem::products_on_flag"></a>`lem::products_on_flag` << [10_rank/1_slopes::def::distance](1_slopes.md#10_rank/1_slopes::def::distance), [10_rank/2_middle::def::balls](2_middle.md#10_rank/2_middle::def::balls), [10_rank/2_middle::def::rectangle](2_middle.md#10_rank/2_middle::def::rectangle)

**Lemma (Products with one common flag).**
Let $\rho:G\to\operatorname{GL}(V)$ be a representation, $W\le B\le V$ and $Y\subseteq B_{2v}$ nonempty. Suppose $v\ge1$, $M\ge3$, $R\ge vM^4$ and

$$
 \begin{aligned}
      \delta(\rho(g)W,W)+\delta(\rho(g)B,B)&\le b &&(g\in B_R),\\
      \partial(\rho(y)-I;B,W)&\le u &&(y\in Y).
 \end{aligned}
$$

If $x$ is a product of at most $\lfloor M\rfloor$ elements of the form $g(y')^{-1}y g^{-1}$ with $g\in B_M$ and $y,y'\in Y$, then

$$
      \operatorname{rank}(\rho(x)-I)
       \le \dim W+\operatorname{codim}B+b+M(2u+20b).
$$

**Proof.**
Every indicated factor has length at most $2M+4v$. The length of the entire product and each intermediate word in this factorization is bounded by

$$
              M(2M+4v)\le6vM^2\le vM^4 .
$$

Use [middle_model](2_middle.md#10_rank/2_middle::lem::middle_model) on $B_R$ to obtain matrices $D_z$ with rank error at most $3b$ on $B/W$. For $y\in Y$ we have $\operatorname{rank}(D_y-I)\le u+b$. The inverse of $D_z$ differs from $D_{z^{-1}}$ by rank at most $3b$ because $D_1=I$. Thus $D_{(y')^{-1}y}$ differs from $D_{y'}^{-1}D_y$ by rank at most $6b$. The latter matrix minus the identity has rank at most $2(u+b)$.

Conjugating this difference word in the group costs at most another $9b$ in rank error, from two multiplications and one inverse. Matrix conjugation preserves rank after subtracting the identity. Thus a conjugated factor contributes at most $2u+17b$. Multiplying the factors costs at most $3b$ per factor, since the rank after subtracting the identity is subadditive under exact products. This gives $\operatorname{rank}(D_x-I)\le M(2u+20b)$, including the empty product. Transfer back using [middle_model](2_middle.md#10_rank/2_middle::lem::middle_model) and restore the lost input and output dimensions by [rectangle_rules](2_middle.md#10_rank/2_middle::lem::rectangle_rules). $\blacksquare$

---

<a id="10_rank/5_compression::lem::rank_compression"></a>`lem::rank_compression`

**Lemma (Low-rank compression).**
Let $G$ be a group and let $S$ be a finite symmetric subset containing its identity. Let $\rho:G\to\operatorname{GL}(V)$ be an ordinary linear representation over any field. Put $n=\dim V\ge1$. For real $s\ge0$ write $S^s=S^{\lfloor s\rfloor}$, and for subsets $D,A$ write $D^A=\{gxg^{-1}:g\in A,\ x\in D\}$. Use natural logarithms.

There are absolute constants $c_*>0$, $C_*>0$ and $C>0$ for which the following assertion holds for all sufficiently large $X'\ge n$. Suppose

$$
 \frac{n}{(\log X')^{10}}\le p<r\le n,\qquad
 \frac p r<c_*,\qquad
 \log M\ge(\log\log X')^5,\qquad v\ge1,\qquad U\ge vM^{C_*}.
$$

Let $\varnothing\ne D\subseteq S^v$ satisfy $\operatorname{rank}(\rho(y)-I)\le p$ for every $y\in D$. Then there is a nonempty $D'\subseteq D$ with

$$
   \log|D'|\ge\log|D|-1-
             C\frac p r\log\left(\frac{\mathrm e r}{p}\right)\log|S^U|
$$

such that

$$
    \operatorname{rank}(\rho(x)-I)\le r
                \qquad\left(x\in\left(((D')^{-1}D')^{S^M}\right)^M\right).
$$

In particular, the conjugators may be chosen independently for each of up to $\lfloor M\rfloor$ factors. Neither irreducibility nor faithfulness is required.

**Proof.**
Take $c_*=10^{-12}$, $C_*=20000$ and $C=10^{11}$. Use the scales of [schedule](4_iteration.md#10_rank/4_iteration::def::schedule), in particular $\varepsilon=M^{-3}$ and $\tau=r/(100n)$. The lemma [terminal_flag](4_iteration.md#10_rank/4_iteration::lem::terminal_flag) gives the indicated size bound, a single element $h\in D'$ and a flag $W\le B\le V$. Set $Y=h^{-1}D'$. Then $Y\subseteq S^{2v}$ and $Y^{-1}Y=(D')^{-1}D'$.

The radius $U_J$ is at least $vM^4$ by [budget](4_iteration.md#10_rank/4_iteration::lem::budget). Apply [products_on_flag](#10_rank/5_compression::lem::products_on_flag) at this radius with $u=n\varepsilon$ and $b=n\varepsilon^9$. The resulting rank is at most

$$
  2\tau n+nM^{-27}+2nM^{-2}+20nM^{-26}
          \le r/50+23nM^{-2}\le r.
$$

The last inequality holds uniformly since $r\ge n(\log X')^{-10}$ and $M^{-2}(\log X')^{10}$ tends to zero under the stated lower bound on $\log M$. As $(D')^{-1}D'$ contains the identity, shorter products are included. $\blacksquare$
