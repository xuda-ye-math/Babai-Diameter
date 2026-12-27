---
namespace: 30_exclusion/6_centralizers
imports:
  - ../29_selection/1_data.md
  - ../7_local/2_trace.md
  - ../7_local/3_chains.md
  - ../7_local/4_balls.md
  - 1_data.md
  - 2_columns.md
  - 4_entropy.md
---

# Testing short conjugates and returning differences

We fix an admissible choice and use the successive projections<sup>[scales](1_data.md#30_exclusion/1_data::def::scales), [deletion](4_entropy.md#30_exclusion/4_entropy::def::deletion)</sup>. The last enlargement of the acting group can introduce conjugators outside the model. The conjugates used for testing still belong to the simple normal subgroup.

---

<a id="30_exclusion/6_centralizers::def::transition"></a>`def::transition` << [30_exclusion/1_data::def::scales](1_data.md#30_exclusion/1_data::def::scales), [30_exclusion/4_entropy::def::deletion](4_entropy.md#30_exclusion/4_entropy::def::deletion), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Definition (One enlargement of the acting group).**
Fix the element $p_0$ of [retained](2_columns.md#30_exclusion/2_columns::lem::retained). For $0\le i\le n$ put

$$
     K_i=\langle F_i\rangle,\qquad H_i=\langle\mathcal D,F_i\rangle,
            \qquad N_i=\langle p_0^{H_i}\rangle .
$$

Here $p_0^U=\{g p_0 g^{-1}:g\in U\}$. We have $p_0\in H_i$ because $\partial B\subseteq\langle\mathcal D\rangle$. The groups $H_i$ increase and $N_i\triangleleft H_i$. Set

$$
  (\Sigma,H')=
     \begin{cases}
         (\mathcal D\cup F_{i+1}, H_{i+1}),&i<n,\\
         (\Omega,L_{\rm ext}),&i=n ,
     \end{cases}
      \qquad N'=\langle p_0^{H'}\rangle .
$$

In either case $1\in\Sigma=\Sigma^{-1}\subseteq\mathcal V_2$, $H'=\langle\Sigma\rangle$ contains $H_i$ and $N_i\le N'\le T$. Use

$$
               n_0=\lceil 10^4\gamma^{-2}\log(2d)\rceil,\qquad
               \mathcal G=\Sigma^{n_0}.
$$

When $i<n$, each occurrence of a letter in a word on $\mathcal D,\{p_0^{\pm1}\},F_{i+1}$ is assigned to one of these sets, also in the case of membership in several sets. Write $w^\circ$ for the word obtained by deleting the occurrences assigned to $F_{i+1}$. For an inverse word use the same assignments in the reverse order.

---

<a id="30_exclusion/6_centralizers::lem::truncate"></a>`lem::truncate` << [def::transition](#30_exclusion/6_centralizers::def::transition), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Testing the normal closure).**
If $u\in V_2$ commutes with $p_0^g$ for every $g\in\mathcal G$, then $u\in C_T(N')$.

**Proof.**

1. **Generation using local volume.** Let $M_j=\langle p_0^{\Sigma^j}\rangle$. Equality at any two consecutive levels gives $M_j=N'$ since conjugation by each element of $\Sigma$ then carries $M_j$ into itself. We claim $M_{2P}=N'$. Use the counting argument of [short_closure](../7_local/4_balls.md#7_local/4_balls::lem::short_closure) inside $T$. In the absence of an equality up to level $2P$, choose

   $$
           z_j\in p_0^{\Sigma^j}\setminus M_{j-1}
                  \quad(1\le j\le2P).
   $$

   These are all in $T$ by normality and lie in $V_{2+8P}$ since $p_0\in V_2$ and $\Sigma\subseteq\mathcal V_2$. All $2^{2P}$ products $z_1^{e_1}\cdots z_{2P}^{e_{2P}}$ with $e_j\in\{0,1\}$ are distinct by cancellation from the largest differing index. They lie in $V_{2P(2+8P)}\subseteq V_{P^D}$, contradicting the log volume bound $P<2P\log2$.

2. **Shortening tests.** For $0\le j\le n_0$ set

   $$
             C(j)= V_{P^3}\cap C_T(p_0^{\Sigma^j}).
   $$

   All test elements lie in $V_{2+4n_0}\subseteq V_{P^3}$, since $n_0=O(k)$. If all $n_0$ inclusions were strict, pick one new test at each step and a witness in $C(j-1)$ failing that test. Each witness passes the preceding tests. This contradicts [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) with $u,v$ there both equal to $P^3$, since $(2+4n_0)P^3\le P^D$, $100P^{-D}\le\gamma$ and $n_0>256\gamma^{-2}\log d$.

   Choose $j<n_0$ with $C(j)=C(j+1)$. A member of $C(j)$ then commutes with the tests at level $j+1$. Its conjugate by any generator lies in $C(j)$ provided the conjugate is in $V_{P^3}$, by moving the generator across the commutation relation. Starting with $u\in C(n_0)$, this applies through $2P$ steps since all such conjugates have radius at most $2+8P$. Hence all of them commute with $p_0$. Equivalently $u$ commutes with $p_0^{\Sigma^{2P}}$ and thus with $N'$. $\blacksquare$

---

<a id="30_exclusion/6_centralizers::lem::erase"></a>`lem::erase` << [def::transition](#30_exclusion/6_centralizers::def::transition), [30_exclusion/2_columns::def::columns](2_columns.md#30_exclusion/2_columns::def::columns)

**Lemma (Erasing letters with small displacement).**
Let $i<n$. Suppose a word $w$ as in [transition](#30_exclusion/6_centralizers::def::transition) has length $O(k)$ and $w^\circ=1$ in the group. Then $r_{J_{i+1}}(w)=O(ks)$, uniformly with fixed constant in the length bound.

**Proof.**
Let $J'=J_{i+1}$. Approximate $w$ by the matrix product and replace the specified occurrences of $F_{i+1}$ by the identity, working from right to left. The current suffix product $U$ uses only matrices for $\mathcal D$ and $p_0^{\pm1}$. Thus by [retained](2_columns.md#30_exclusion/2_columns::lem::retained) and telescoping,

$$
         \|[J',U]_{\rm add}\|_2\ll k\tau^3\sqrt d=o(s) .
$$

For a deleted occurrence of $y\in F_{i+1}$ its cost on the right projection is at most

$$
 \|(\pi(y)-I)U J'\|_2
    \le\|(\pi(y)-I)J'U\|_2+2\|[J',U]_{\rm add}\|_2
    \le s+o(s).
$$

Left prefixes are unitary. All prefixes for both group products are in $V_{O(k)}$, so the two product errors total $O(kP^{-D}\sqrt d)=o(s)$. Since $\pi(w^\circ)=I$ the result follows. $\blacksquare$

---

<a id="30_exclusion/6_centralizers::lem::cosets"></a>`lem::cosets` << [def::transition](#30_exclusion/6_centralizers::def::transition), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Lemma (A large class of conjugated differences).**
For each $g\in\mathcal G$ and each $U\in\mathscr Y$ there exists $U_g\subseteq U$ with

$$
            h(U_g)\ge h(U)-2m,\qquad
            (\partial U_g)^g\subseteq H_i\cap V_{k^3}.
$$

**Proof.**
Every set $\mathcal X\subseteq V_{v_0/4}$ with $r_{J_{i+1}}\le k^3s$ occupies fewer than $\lceil e^m\rceil$ left cosets of $K_i$. Representatives in $\mathcal X$ of distinct cosets have no pair with difference in $F_i$, since $F_i\subseteq K_i$. Apply [return](4_entropy.md#30_exclusion/4_entropy::lem::return).

For $i<n$, choose a word of $g$ on $\mathcal D\cup F_{i+1}$ of length at most $n_0$. Fix $x_0\in U$. For $x\in U$ set

$$
          b_x=x_0^{-1}x\in\mathcal D,\qquad
          w_x=b_x^g(b_x^{g^\circ})^{-1}.
$$

Use the indicated word of $g$, the word $g^\circ$ consisting of letters assigned to $\mathcal D$, and assign $b_x$ also to $\mathcal D$. Deleting the specified letters gives $w_x^\circ=1$. Each $w_x$ has radius $O(k)$ and displacement $O(ks)$ by [erase](#30_exclusion/6_centralizers::lem::erase).

Thus there are fewer than $\lceil e^m\rceil$ possible cosets $w_x K_i$. Choose the largest label class. Since $b_x^{g^\circ}\in H_i$ and $K_i\le H_i$, all its $b_x^g$ lie in a common left coset of $H_i$. Hence all conjugated differences of the class belong to $H_i$.

For $i=n$ use the set $U^g\subseteq T\cap\mathcal V_{1+4n_0}\subseteq V_{v_0/4}$ by normality, with $J_{n+1}=0$. Take a largest class of common left $K_n$-coset directly. This step makes no evaluation of $\pi$ at an external conjugator. In both cases the log loss is at most $2m$, and the conjugated differences have radius at most $2+4n_0<k^3$. $\blacksquare$
