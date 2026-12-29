---
namespace: 10_scales/1_parameters
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
---

# Scales on a sequence of classical groups

The original group bounds the orders of all sections. A separate length scale allows simultaneous use of finitely many local models and estimates with fixed exponents.

---

<a id="10_scales/1_parameters::as::scales"></a>`as::scales` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/3_classical::def::classical](../1_foundations/3_classical.md#1_foundations/3_classical::def::classical)

**Assumption (A sequence with large diameter).**
Let $G$ run through a sequence of nonabelian finite simple classical groups of natural dimension $n\to\infty$. Let $S=S^{-1}\ni1$ generate $G$. Write

$$
 X=\lceil\log|G|\rceil,\qquad W=\lceil\log_2(2X)\rceil,\qquad
 Y=2^W,\qquad \ell=\log W .
$$

Suppose that $\lambda=\log\Delta(G,S)/(W\ell)\to\infty$. Discard an initial segment so all the following quantities are defined. Set

$$
\begin{aligned}
 j&=\min\{\sqrt{\log\ell},\lambda^{1/5}\},&
 P&=\lceil\exp(j^3 W\ell)\rceil,\\
 R&=\lceil\exp(j\ell)\rceil,&
 U_*&=\lceil\exp(W\ell)\rceil,\\
 m&=\lceil\ell\sqrt j\rceil,&
 b_*&=(\log 2) W^{\sqrt j}.
\end{aligned}
$$

Here $U_*$ limits the displacement queries in a single step. The number $b_*$ is a threshold for the natural logarithm of a set size. All assertions made for sufficiently large indices are uniform over the groups, subsets and choices specified at that index.

---

<a id="10_scales/1_parameters::lem::slack"></a>`lem::slack` << [as::scales](#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Length and order bounds).**
The order of any section $Q$ of $G$ satisfies $h(Q)\le X<Y\log2$, and $h(G)\asymp Y$. We have $n<P$, $j\to\infty$ and

$$
 \log P\sim j^3 W\ell=o(\log\Delta(G,S)),\qquad
 \log\log P\sim\ell,\qquad
 W\ell=o(\log P),\qquad j^2W\ell=o(\log P).
$$

For every fixed $c>0$, eventually $B_{P^c}\ne G$ and

$$
 (YU_*)^c=P^{o(1)},\qquad W^c=o(b_*),\qquad
 R^c<U_*,\qquad c^m W^c=R^{o(1)} .
$$

**Proof.**
The definition gives $2X\le Y<4X$ and $X-1<h(G)\le X$. A section has order at most $|G|$. By the order estimate for a [classical](../1_foundations/3_classical.md#1_foundations/3_classical::def::classical) group, $n^2\ll X$. Thus $\log n=O(W)$.

Both entries in the minimum defining $j$ tend to infinity, and $j^3/\lambda\le\lambda^{-2/5}$. Taking the logarithm of $P$ gives the first equivalence and the stated small ratios. In particular $n<P$ and $\Delta(G,S)>P^c$ eventually. Taking another logarithm gives $\ell+3\log j+\log\ell+o(1)\sim\ell$, since $j\le\sqrt{\log \ell}$.

We have $\log(YU_*)=O(W\ell)$ and $\log b_*=\sqrt j\,\ell+O(1)$. Finally $\log R\sim j\ell=o(W\ell)$ and $m+\ell=o(j\ell)$, which give the last two estimates. $\blacksquare$
