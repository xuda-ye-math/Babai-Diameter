---
namespace: 22_caps/7_activity
imports:
  - ../1_foundations/1_notation.md
  - ../20_rectangles/2_stability.md
  - 1_windows.md
  - 2_local.md
  - 4_automorphisms.md
  - 6_refinement.md
---

# A commuting family with centralizer tests

Use detection data and nested windows<sup>[detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [windows](1_windows.md#22_caps/1_windows::def::windows)</sup>. Write $U_s=J_{\rm loc}^{\lfloor s\rfloor}$, $a=\Gamma/E$, $R_g=\lceil e^{3W_g}\rceil$, $h(Y)=\log|Y|$ and $\partial Y=Y^{-1}Y$.

---

<a id="22_caps/7_activity::lem::digits"></a>`lem::digits` << [22_caps/1_windows::def::detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Recording nearly trivial unitary coordinates).**
Let $L_1\to\infty$ be integral with $L_1=P^{o(1)}$ and $\theta=L_1^{-4}$. Let $\mathcal Z\subseteq U_1$ be nonempty. For each $z\in\mathcal Z$ let $M_z$ be a unitary on a common nonzero subspace $F$, with

$$
             \|\pi(z)|_F-M_z\|\le P^{-20},\qquad
                         \|M_z-I_F\|\le4\theta ,
$$

viewing both maps as taking values in the ambient space. Then some $\mathcal Z'\subseteq\mathcal Z$ has

$$
    h(\mathcal Z')\ge h(\mathcal Z)
                 -\frac{h(\mathcal Z^{\le L_1})}{\lfloor\log_{1000}L_1\rfloor},
       \qquad \|M_z-M_{z'}\|\le\theta/3\quad(z,z'\in\mathcal Z').
$$

Here the power with superscript $\le L_1$ includes all products of at most $L_1$ letters, in their displayed orientation. The result holds also for $F=0$. The same conclusion holds on replacing $(P,\pi)$ by $(X,\pi_+)$ and $U_1$ by $V_X$.

**Proof.**
For $F\ne0$ take a maximal subset $\mathcal Z_0$ with pairwise distances $>\theta/6$. Set $q=\lfloor\log_{1000}L_1\rfloor$. To a tuple $(z_i)_{0\le i<q}$ in $\mathcal Z_0$ assign the product of the $z_i^{1000^i}$ in increasing order. It has length at most $L_1$. Its model restricted to $F$ is within $2L_1 P^{-20}$ of the corresponding product of $M_{z_i}^{1000^i}$, by telescoping and local multiplication. That last product equals

$$
               I_F+\sum_{i<q}1000^i(M_{z_i}-I_F)
                              +O(L_1^2\theta^2)
$$

in operator norm, by expanding and summing the binomial tail. At the largest differing index $j$ of two tuples the two linear terms differ by more than $1000^j\theta/6$. Lower terms cost at most $8\theta\sum_{i<j}1000^i<1000^j\theta/100$, and the remaining errors are $o(\theta)$.

The map is injective, so $q h(\mathcal Z_0)\le h(\mathcal Z^{\le L_1})$. A largest part of the cover by balls of radius $\theta/6$ proves the result. For $F=0$ keep the entire set. With the long model, $V_{X L_1}$ is covered, and the same telescoping uses $X^{-1000}\le X^{-20}$. $\blacksquare$

---

<a id="22_caps/7_activity::lem::probe"></a>`lem::probe` << [22_caps/6_refinement::def::refined](6_refinement.md#22_caps/6_refinement::def::refined)

**Lemma (A single conjugating element).**
Let $Y\subseteq S$ give refined tests with $h(Y)\ge(1-O(\eta))\Gamma$. Put $B_Y=\partial Y$. If $B_Y$ fails to centralize the specified $A$, there is an $x\in A$ of $S$-length $\exp(O(W))$ and a family

$$
        B\subseteq\{[x,u]:u\in B_Y^2\}\cap C_T(B_Y),
                          \qquad h(B)\ge a/2.
$$

**Proof.**

By [normal_tests](2_local.md#22_caps/2_local::lem::normal_tests) with $M=H=\langle S\rangle$ and trivial modulus, some $x_*\in (A\cap S^{N_A})^{S^q}$ fails to centralize $B_Y$, where $q$ is the length in that lemma. Otherwise every element of $B_Y$ would centralize $A$ by its normal generating property in [central_tests](2_local.md#22_caps/2_local::lem::central_tests). The required generation of $H$ within $U_{P^5}$ holds since $S\subset U_1$.

1. **Two length bounds.** Start at an integer $r_1=\lceil e^{C_1 W}\rceil$ large enough to contain $x_*$ and its commutators with $B_Y$ in $S^{r_1}$. Among $\lceil W\rceil$ consecutive intervals of ratio $20$ starting at $r_1$ there is a left endpoint $r$ with

   $$
           h(S^{20r})-h(S^r)\ll\eta\Gamma/W=o(a).
   $$

   Indeed all the powers lie in $\langle S\rangle\cap V_{R_s}$ by [alphabet](2_local.md#22_caps/2_local::def::alphabet), the cap is $\Gamma$, and $h(S)\ge h(Y)$. Now take $L_1=\lceil e^{C_2 E}\rceil$ with $C_2$ a sufficiently large fixed constant and put $\theta=L_1^{-4}$. We have

   $$
            h(S^{20rL_1})\le2\Gamma,\qquad
          2\Gamma/\lfloor\log_{1000}L_1\rfloor\le a/10
   $$

   by the longer cap, since $E=o(\log R_l)$. All block approximations from the refined tests apply to words of the displayed lengths, since $20rL_1=P^{o(1)}$.

2. **Collisions on successive orbits.** Whenever $p\in A\cap S^{2r}$ does not centralize $B_Y$, it fails the passing test. Hence each left coset of $C_T(p)$ meets $Y$ in proportion less than $e^{-a}$. For a subset $Y_1\subseteq Y$ of log loss $o(a)$ and $u_2\in Y_1$ this implies

   $$
           h(\{[p,u_2^{-1}u]:u\in Y_1\})\ge a-o(a),
   $$

   since equal outputs give a pair with $u^{-1}u'\in C_T(p)$. Applied to $x_*$ and $Y$ this already gives the result if all those outputs centralize $B_Y$. Otherwise start with one noncentralizing output as $p\in A\cap S^{2r}$.

   Maintain that the block scalars of $p$ are within $\theta$ of one on all orbits already processed for the permutation group generated by $\sigma(B_Y)$. Initially this list is empty. On the next orbit record the images of its blocks under $\sigma(u)$ for $u\in Y$.

   By comparing to one fixed $u\in Y$, there are at most $R_g!$ choices, since all permutations differ on the right by elements of the orbit group. A largest class $Y_1$ costs $o(a)$ by [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons). With $u_2\in Y_1$ form

   $$
          \mathcal Z=\{[p,v]:v=u_2^{-1}u,\ u\in Y_1\}
                                 \subseteq A\cap S^{6r}.
   $$

   Here $v$ fixes each block in the new orbit, and it permutes those in the previously processed orbits. Replacing $p$ by its block scalars and $v$ by its block permutation unitary in the commutator shows that on the union $F$ of the processed and new orbits each $z\in\mathcal Z$ has block scalars within $2\theta+O(P^{-75})\le3\theta$ of one. The approximation by those scalars has error at most $P^{-75}$.

   Apply [digits](#22_caps/7_activity::lem::digits) on $F$ and the longer cap to obtain $\mathcal Z'$ with $h(\mathcal Z')\ge .9a-o(a)$ and diameter at most $\theta/3$ in these scalars. The product map $\mathcal Z'\times S^r\to S^{20r}$ has a fiber of size at least $\exp(.8a)$ by the shorter interval estimate. Its first coordinates are distinct. Fix one $z=[p,v]$ in that fiber. For each other $z'=[p,v']$ there we have

   $$
            1\ne p'=z^{-1}z'\in A\cap S^{2r},
                  \qquad p'=[p^v,v'v^{-1}].
   $$

   The length follows by canceling the left coordinates of the equal products against the right coordinates. The identity follows from $z^{-1}z'=p^v(p^{v'})^{-1}$. Thus the scalars of $p'$ on $F$ are within $\theta/3+O(P^{-75})\le\theta$ of one, using the approximation for the new shorter representative.

   If all these distinct elements centralize $B_Y$, take them as $B$ with $x=p^v\in S^{3r}$. Otherwise use one that does not as the new $p$. Each repetition adds an orbit, and a nonidentity $p$ cannot have all its scalars within $\theta$ of one, by the trace gap. This proves termination. Only the counting estimate used words of length comparable to $rL_1$. $\blacksquare$

---

<a id="22_caps/7_activity::def::activity"></a>`def::activity` << [22_caps/2_local::def::alphabet](2_local.md#22_caps/2_local::def::alphabet)

**Definition (Centralizer activity).**
Relative to a local alphabet $S_0$, use a pairwise commuting nonempty $B$, a symmetric $Y_0$ containing $1$, a family $\mathscr Y$ of one or two nonempty sets and a symmetric $\mathcal D$ containing $1$, all consisting of $S_0$-words of length $\exp(O(W))$. Require

$$
 \begin{gathered}
   [B,\mathcal D]=1,\qquad
   B\cup Y_0\cup\partial Y_0\cup\partial B\cup
       \bigcup_{U\in\mathscr Y}\partial U\subseteq\mathcal D .
 \end{gathered}
$$

We say the data have centralizer activity at level $a$ if, whenever $p_0\in\partial B$ and $z\in U_1$ with $[z,p_0]\ne1$, there is a $U\in\mathscr Y$ for which

$$
         |U\cap w C_T(z)|< e^{-a}|U|\qquad(w\in T).
$$

This property passes to any nonempty subset of $B$ with the other data unchanged.

---

<a id="22_caps/7_activity::prop::active"></a>`prop::active` << [def::activity](#22_caps/7_activity::def::activity)

**Proposition (A large continuing alphabet).**
Given a local alphabet $S_0$ with $h(S_0)\ge(1-O(\eta))\Gamma$, there are data with centralizer activity at level $a=\Gamma/E$ and

$$
               h(B)\ge a/2,\qquad
               h(Y_0)\ge h(S_0)-O_{\gamma}(aW_g).
$$

**Proof.**
Use [refine](6_refinement.md#22_caps/6_refinement::lem::refine) to choose $S,Y,A$ and put $B_Y=\partial Y$. If $B_Y$ centralizes $A$, use [central_case](4_automorphisms.md#22_caps/4_automorphisms::prop::central_case) and take $B$ to be its stable family, $Y_0$ its continuing symmetric alphabet and $\mathscr Y=\{B\}$.

A left coset meeting $B$ in proportion at least $e^{-a}$ would give a restriction whose differences commute with $z$. By stability<sup>[stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable)</sup> on $U_{P^{10}}$ this would force $z$ to centralize $\partial B$.

Otherwise take $x,B$ from [probe](#22_caps/7_activity::lem::probe), $Y_0=B_Y$ and $\mathscr Y=\{Y,Y^x\}$. Since $B\subseteq A$ and $A$ is abelian, $B$ also centralizes $B_Y^x$.

If both sets had left cosets of $C_T(z)$ meeting them in proportions at least $e^{-a}$, both $z$ and $x^{-1}zx$ would pass the refined tests<sup>[refined](6_refinement.md#22_caps/6_refinement::def::refined)</sup>. The lengths are valid since $x\in S^P$ and $z\in U_1$. Thus $z$ would centralize every $[x,u]$ with $u\in B_Y^2$, hence $\partial B$.

In both cases take the symmetric closure of the required union for $\mathcal D$. Its letters centralize $B$. The length and size bounds follow from the corresponding choices, with $|B_Y|\ge |Y|$ in the second case. $\blacksquare$
