---
namespace: 29_selection/9_probe
imports:
  - 6_local.md
  - 8_visible.md
  - ../20_rectangles/2_stability.md
  - ../22_caps/7_activity.md
  - 1_data.md
---

# Choosing one conjugating element

A short orbit argument will supply a commuting family in a single set of commutators. Here the two growth estimates needed for collisions come from words in an abelian normal subgroup. Excess growth of these words already supplies a stable commuting set.

---

<a id="29_selection/9_probe::lem::probe"></a>`lem::probe` << [29_selection/6_local::def::local_scale](6_local.md#29_selection/6_local::def::local_scale), [29_selection/8_visible::def::visible](8_visible.md#29_selection/8_visible::def::visible), [29_selection/8_visible::def::aligned](8_visible.md#29_selection/8_visible::def::aligned), [29_selection/8_visible::def::passing](8_visible.md#29_selection/8_visible::def::passing), [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable)

**Lemma (A conjugating element or a stable set).**
Assume $A$ is the maximal subgroup of the local scale and that we have the alignment and the set $Y$ with the conclusions of [tests](8_visible.md#29_selection/8_visible::lem::tests). Suppose $\Omega=\partial Y$ does not centralize $A$. For $N=\lceil e^{C_p W}\rceil$ with $C_p$ depending only on $\gamma,C_d,C_A$, one of the following holds.

- There is a stable set $B_1\subseteq A\cap S^N$ at cost $a_0$ with $h(B_1)\ge a_0$.
- There are $x\in A\cap S^N$ and a set $B\subseteq A\cap C_H(\Omega)$ of log size at least $a_0/2$ consisting of commutators $[x,u]$ with $u\in\Omega^2$.

**Proof.**

1. **Words inside the abelian subgroup.** Use the conjugation test in part 1 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools) with $M=H$ and trivial modulus. Here $S\subseteq U_1$ generates $H$, $A\cap S^{N_A}\subseteq S^P$ normally generates $A$ and $\Omega\subseteq U_2$. Thus there is

   $$
       x_*\in (A\cap S^{N_A})^{S^q},\qquad
       q=\lceil 10^7\gamma^{-2}\log(2d)\rceil ,
   $$

   which fails to centralize $\Omega$. Otherwise all of $\Omega$ would centralize $A$. Write $c_*(u)=[x_*,u]$ and set, for positive integers $n$,

   $$
       T_n=\{c_*(u)^{\pm1}:u\in\Omega^n\}^n
                  \subseteq A\cap S^{2n(N_A+2q+2n)} .
   $$

   These are symmetric increasing sets containing $1$. Put

   $$
        m=\lceil30W\rceil,\qquad L=\lceil e^{1000 W}\rceil,
        \qquad n_*=20^{m+1}L,\qquad\theta=L^{-4}.
   $$

   Choose $C_p$ so $N\ge 10n_*(N_A+2q+2n_*)$, possible since $\log k=o(W)$. Thus $T_{n_*}\subseteq U_P$. If $h(T_{n_*})>2a_0 W$, apply [restrict](6_local.md#29_selection/6_local::lem::restrict) to obtain the first outcome.

   Otherwise there is $r=20^i$, $0\le i<m$, with

   $$
      h(T_{20r})-h(T_r)\le a_0/10,\qquad
      \frac{h(T_{20rL})}{\lfloor\log_{1000}L\rfloor}\le a_0/10.
   $$

   The first follows by summing the increments. The second holds for each such $r$ by the bound on $h(T_{n_*})$.

2. **Recording small scalars.** Use the original blocks of $A$ on the full space in [aligned](8_visible.md#29_selection/8_visible::def::aligned). For $z\in T_{n_*}$ let $D_z$ consist of its block scalars. By part 2 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools), $\|\pi(z)-D_z\|\le P^{-75}$. Suppose $\mathcal Z\subseteq T_{6r}$ is nonempty and on a given sum of blocks $F_0$ we have $\|(D_z-I)|_{F_0}\|\le3\theta$ for $z\in\mathcal Z$. Then some $\mathcal Z'\subseteq\mathcal Z$ of log loss at most $a_0/10$ has diameter at most $\theta/3$ in these restricted matrices.

   Indeed, use the counting argument of [digits](../22_caps/7_activity.md#22_caps/7_activity::lem::digits). Take a maximal subset of $\mathcal Z$ with pairwise distances $>\theta/6$. For each tuple $(z_i)_{0\le i<l}$ from the subset, $l=\lfloor\log_{1000} L\rfloor$, the product of $z_i^{1000^i}$ in order belongs to $T_{20rL}$. Restricted to $F_0$ its model equals

   $$
       I_{F_0}+\sum_{i<l}1000^i(D_{z_i}-I)|_{F_0}
                       +O(LP^{-75}+L^2\theta^2)
   $$

   in operator norm by telescoping and the binomial tail bound. The words use only $U_P$ since every prefix of at most $L$ factors from $T_{6r}$ belongs to $T_{20rL}$.

   At the last differing index $i$, the difference in the linear term has norm greater than $1000^i\theta/6$. Lower terms cost at most $6\theta\cdot 1000^i/999$ and the errors are $o(\theta)$. Thus these products distinguish all tuples. By step 1 the separated set has log size at most $a_0/10$. Taking a largest ball of radius $\theta/6$ around its elements proves the assertion, including the trivial case $F_0=0$.

3. **Collisions on one orbit at a time.** As in [probe](../22_caps/7_activity.md#22_caps/7_activity::lem::probe), for $p\in A\cap S^P$ failing to centralize $\Omega$, no left coset of $C_T(p)$ meets $Y$ in a proportion at least $e^{-a_0}$. Such an intersection would make $p$ pass, contradicting [tests](8_visible.md#29_selection/8_visible::lem::tests). For $Y_1\subseteq Y$ of log loss $o(a_0)$ and $y_2\in Y_1$, it follows that

   $$
       h(\{[p,y_2^{-1}y]:y\in Y_1\})\ge a_0-o(a_0),
   $$

   since equal outputs give $y^{-1}y'\in C_T(p)$. For $p=x_*$ and $Y_1=Y$, if all the outputs centralize $\Omega$ this gives the second outcome. Otherwise take a noncentralizing output as $p\in T_r^2$.

   Process the orbits of $\langle\sigma_{\rm b}(\Omega)\rangle$ on the blocks. Maintain such a $p\in T_r^2$ with all its block scalars within $\theta$ of one on the processed orbits. On the next orbit record the images of its blocks under $\sigma_{\rm b}(y)$, $y\in Y$. Comparing with one fixed $y\in Y$ shows there are at most $R_g!$ possibilities, by the orbit bound of [align_or_enlarge](8_visible.md#29_selection/8_visible::lem::align_or_enlarge). Keep a largest class $Y_1$, of log loss $o(a_0)$ by [prepare](1_data.md#29_selection/1_data::lem::prepare). For $y_2\in Y_1$ take

   $$
           \mathcal Z=\{[p,v]:v=y_2^{-1}y,\ y\in Y_1\}.
   $$

   Here $v\in\Omega$ fixes each block in the new orbit and permutes the blocks of the earlier orbits. The identity $c_*(u)^v=c_*(v)^{-1}c_*(vu)$ gives $p^v\in T_{4r}$ since $p$ uses at most $2r$ factors and $vu\in\Omega^{r+1}$ for $u\in\Omega^r$. Thus $\mathcal Z\subseteq T_{6r}$. On the sum $F_0$ of the earlier and new orbits, compare the commutator using the scalars of $p$ and the block permutation unitary for $v$. This shows $\|(D_z-I)|_{F_0}\|\le 2\theta+O(P^{-75})\le3\theta$ for $z\in\mathcal Z$.

   Step 2 supplies $\mathcal Z'$ with $h(\mathcal Z')\ge .9a_0-o(a_0)$. The product map

   $$
                  \mathcal Z'\times T_r\longrightarrow T_{20r}
   $$

   has a fiber of size at least $\exp(.8a_0-o(a_0))$ by step 1. Its first coordinates are distinct. Fix one $z=[p,v]$ in that fiber. For each first coordinate $z'=[p,v']$ in the fiber, put

   $$
          p'=z^{-1}z'\in T_r^2,\qquad
          p'=p^v(p^{v'})^{-1}=[p^v,v'v^{-1}] .
   $$

   Membership in $T_r^2$ follows by cancellation against the second coordinates. Comparing the scalars of $p'$ with those of $z,z'$ gives distance to one at most $\theta/3+O(P^{-75})\le\theta$ on $F_0$.

   If all these $p'$ centralize $\Omega$, they give the second outcome with $x=p^v\in T_{4r}$. Otherwise use one noncentralizing $p'$ as the next $p$. The length bound is unchanged. Once all orbits are processed, $\|\pi(p)-I\|\le\theta+P^{-75}$ would force $p=1$ by the trace gap. So the second outcome is reached. $\blacksquare$
