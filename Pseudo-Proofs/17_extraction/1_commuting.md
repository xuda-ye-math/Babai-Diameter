---
namespace: 17_extraction/1_commuting
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/2_blocks.md
  - ../7_local/2_trace.md
  - ../8_soluble/1_extraction.md
  - ../8_soluble/3_commuting.md
  - ../15_depth/5_support.md
  - ../16_closures/1_graph.md
---

# Extracting commuting words at two scales

---

<a id="17_extraction/1_commuting::lem::local"></a>`lem::local` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Commuting words under a local volume bound).**
Let $M\to\infty$, $k_m=\log M$. Suppose increasing balls in a finite group satisfy $\log |V_{M^{500}}|\le M$. On $V_{M^{400}}$ assume a local unitary model of dimension $d\le M^3$, operator error at most $M^{-1000}$ and fixed trace gap $\gamma>0$. Let $Y\subseteq V_1$ generate a soluble group of derived length $o(k_m)$. Suppose

$$
          b=\log|Y|\ge k_m^5,\qquad
          L_*=\log(k_m^4(2+d/b))=o(k_m).
$$

There is a pairwise commuting set $A$ such that

$$
   A\subseteq (Y\cup Y^{-1}\cup\{1\})^{\lceil\exp(C_\gamma L_*)\rceil},
   \qquad \log|A|\gg_\gamma b/\log^2(2+d/b).
$$

**Proof.**
Decrease the trace gap if necessary to make it less than $1/4$. The local alternative of [sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::as::sample) holds with $X=M$, $s=1$ and $k=k_m$. By [derived_sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::derived_sample) some $Y'\subseteq Y$ has $S=(Y')^{-1}Y'$ of log size at least $(1-o(1))b$ generating a group of derived length $O_\gamma(L_*)$. Use [commuting_sample](../8_soluble/3_commuting.md#8_soluble/3_commuting::thm::commuting_sample), observing that $\log(2k_m)=O(L_*)$. $\blacksquare$

---

<a id="17_extraction/1_commuting::thm::cover"></a>`thm::cover` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [16_closures/1_graph::as::block_model](../16_closures/1_graph.md#16_closures/1_graph::as::block_model)

**Theorem (Covering by cosets of a subgroup of small derived length).**
Let $1\in Y=Y^{-1}$ generate $H$ with $\log|H|\le X$ and let $U\triangleleft H$ be soluble. Put $K=\log X\to\infty$, $W>0$, $\log K=o(W)$, $W=o(K)$ and $R=\lceil e^W\rceil$.

On $Y^{\lfloor X^{8500}\rfloor}$ assume a local unitary model of dimension $d\le X^3$, error $\le X^{-1000}$ and fixed trace gap $\gamma>0$. Then there exists $D\triangleleft H$ contained in $U$ such that

$$
    \operatorname{dl}D\ll_\gamma W^{2/3}\log^{1/3}(2+W)+\log(2K).
$$

For every $g\in H$, the part of $Y^{\lfloor X^{1000}\rfloor}$ in $gU$ lies in at most $\exp(O_\gamma(L))$ left cosets of this same $D$, where

$$
                L=\frac dR\log^2(2R)+(R\log(2R))^3.
$$

**Proof.**
We may decrease $\gamma$ to at most $1/10$. Write $\widetilde Y=Y^{\lfloor X^{4010}\rfloor}$ and $\mathcal Z=Y^{\lfloor X^{1000}\rfloor}$. Apply [graph_image](../16_closures/1_graph.md#16_closures/1_graph::lem::graph_image) with letters $\widetilde Y$, valid since $4010+4401<8500$. Take its permutation map $\sigma$ through $\widetilde Y$-length $X^{90}$ and put

$$
    \Theta=\langle\sigma(\widetilde Y)\rangle=\langle\sigma(Y)\rangle,\qquad
    P=\langle\sigma(\widetilde Y\cap U)^\Theta\rangle .
$$

The equality follows from local multiplication on prefixes. The points are blocks, at most $d$ of them, with invariant masses given by their dimensions divided by $d$. If $z\in\widetilde Y$ moves a block, [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action) gives a nonidentity commutator of squared Hilbert–Schmidt displacement at most $4d$ times the moved mass plus $o(1)$. The gap gives at least $2\gamma d$, so the moved mass is at least $\gamma/4$. The group $P$ is soluble by [graph_soluble](../16_closures/1_graph.md#16_closures/1_graph::lem::graph_soluble) since $\widetilde Y\cap U$ has soluble normal closure. Use [small_orbits](../16_closures/1_graph.md#16_closures/1_graph::lem::small_orbits) to obtain $P_1\le P$ normal in $\Theta$ with

$$
     \log[P:P_1]\ll (d/R)\log^2(2R),\qquad
     |P_1 y|\le R.
$$

Let $\mathcal Q$ be the set of $P_1$-orbits with induced probability $\nu$. Both the partition and the masses are preserved by $\Theta$.

**Refinement before taking normal closure.**
Partition $\mathcal Z$ by $U$-cosets, choose an anchor $z_C$ in each resulting class $C$, then subdivide by the coset $\sigma(z_C^{-1}z)P_1$. Each class splits into at most $[P:P_1]$ parts. For the resulting partition $\mathcal C$ set

$$
   \Delta(\mathcal C)=\bigcup_{C\in\mathcal C} C^{-1}C,\qquad
   A(\mathcal C)=\langle\sigma(\Delta(\mathcal C))\rangle.
$$

Since $\Delta(\mathcal C)\subseteq U\cap\widetilde Y$, local multiplication gives $A(\mathcal C)\le P_1$. Refining the partition decreases this subgroup by inclusion.

Set $\kappa=\gamma/1000$, $T=\lceil R\log_2 R\rceil$, $\epsilon=\kappa/(100T)$. Write $A_Q$ for the restriction of a subgroup $A\le P_1$ to $Q$. For each $O\in\mathcal Q$ let

$$
       E(A,O)=\{Q\in\mathcal Q: A\to A_O\times A_Q
                                    \text{ is not onto}\}.
$$

If $A=A(\mathcal C)$ has $\nu(E(A,O))>\epsilon$ for some $O$, pick fresh anchors in all current classes and subdivide each by $\sigma(z_C^{-1}z)|_O$. The new subgroup lies in $\ker(A\to A_O)$. The image of this kernel on each $Q\in E(A,O)$ is a proper subgroup of $A_Q$. Otherwise one could correct the $Q$ restriction arbitrarily after prescribing the $O$ restriction. Therefore

$$
                   \sum_Q\nu(Q)\log |A_Q|
$$

decreases by at least $\epsilon\log 2$ at every step. It starts at most $R\log R$, so at most $O_\gamma((R\log(2R))^2)$ steps occur. Each step costs at most $\log(R!)$ in the logarithm of the number of parts over any one coset. Thus the final partition has at most $\exp(O_\gamma(L))$ parts per $U$-coset, irrespective of their number.

**The common normal subgroup.**
Use the final $\Delta=\Delta(\mathcal C)$, $A=A(\mathcal C)$ and put

$$
      P_*=\langle A^\Theta\rangle\le P_1,\qquad D=\langle\Delta^H\rangle\le U .
$$

Fix $O$. Every $A^\theta$ has $\nu(E(A^\theta,O))\le\epsilon$ by invariance. At most $T$ such groups generate $(P_*)_O$ upon restriction, since every strict enlargement doubles the order and the final order is at most $R!$. Outside the union of their exceptional sets, the joint image contains $(P_*)_O\times 1$ and projects onto $(P_*)_Q$. Thus $\nu(E(P_*,O))\le T\epsilon=\kappa/100$.

We have $\log|\Theta|\le\log(d!)<X^5$. By [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) the group $P_*$ is generated by the conjugates of $\sigma(\Delta)$ by $\sigma(Y)$ words of length at most $X^6$. A product of at most $X^{3000}$ of these generators lifts to a word of length

$$
                 X^{3000}(2X^{1000}+2X^6)<\lfloor X^{4010}\rfloor
$$

in $Y$. Thus its permutation, when nonidentity, moves mass at least $\gamma/4$ by local multiplication and the block bound. By [depth](../15_depth/5_support.md#15_depth/5_support::prop::depth) applied with $\log R=W+o(1)$ we have

$$
           \operatorname{dl}P_*\ll_\gamma W^{2/3}\log^{1/3}(2+W)=o(K).
$$

Now [graph_image](../16_closures/1_graph.md#16_closures/1_graph::lem::graph_image) for $\Delta\subseteq\widetilde Y\cap U$ bounds $\operatorname{dl}D$ as claimed. Each final part lies in a coset of $D$, giving the assertion simultaneously for every $g$. $\blacksquare$

---

<a id="17_extraction/1_commuting::lem::abelian"></a>`lem::abelian` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Short commuting words from soluble letters).**
Let $Y$ generate a finite soluble group $H$ of log order at most $X$. Set $K=\log X\to\infty$, $b=\log|Y|>1$, $S_0=Y\cup Y^{-1}\cup\{1\}$. On $S_0^{\lfloor X^{9000}\rfloor}$ let a local unitary model have dimension $d\le X^3$, operator error at most $X^{-1000}$ and fixed trace gap $\gamma>0$. Suppose

$$
     W>0,\qquad \log K+\log(2+d/b)=o(W),\qquad W=o(\log b).
$$

There is a pairwise commuting set $A$ satisfying

$$
   \log|A|\gg_\gamma b/\log^2(2+d/b),\qquad A\subseteq S_0^{\lceil e^{J}\rceil},
   \qquad J=C_\gamma\big(W^{2/3}\log^{1/3}(2+W)+\log(2K)\big).
$$

In particular for $W=K^{.51}$ the length is at most $\lceil\exp(K^{.35})\rceil$.

**Proof.**
We may reduce $\gamma$ below $1/10$. Since $b\le X$ we have $W=o(K)$. Use [cover](#17_extraction/1_commuting::thm::cover) with letters $S_0$ and $U=H$. The cost of specifying the coset of $D$ containing a letter is

$$
   O_\gamma(d e^{-W}(1+W)^2+e^{3W}(1+W)^3)=o(b)
$$

in logarithmic size. Restrict $Y$ to a largest class $Y'$ for this record. Then $S=(Y')^{-1}Y'$ has $\log |S|\ge(1-o(1))b$ and generates a subgroup of $D$. Use the global choice of [sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::as::sample) with the $S_0$ balls, $s=1$, $k=K$, noting $b\ge K^5$ and $\log(K^4(2+d/b))=o(K)$. The derived length from [cover](#17_extraction/1_commuting::thm::cover) is $o(K)$, so [commuting_sample](../8_soluble/3_commuting.md#8_soluble/3_commuting::thm::commuting_sample) gives both bounds after increasing $C_\gamma$. For the stated power, $J=O_\gamma(K^{.34}\log^{1/3}(2K))=o(K^{.35})$. $\blacksquare$
