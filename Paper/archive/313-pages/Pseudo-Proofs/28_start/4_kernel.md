---
namespace: 28_start/4_kernel
imports:
  - 1_data.md
  - 2_chains.md
  - 3_orbit.md
  - ../7_local/3_chains.md
  - ../25_comparison/4_restriction.md
---

# Short kernels give transfers

We show that, unless there is a transfer, the orbit action distinguishes the values of the full action on short words. All tests here take place on the original subgroup, including when the witnesses come from the setwise stabilizer.

---

<a id="28_start/4_kernel::lem::tests"></a>`lem::tests` << [28_start/3_orbit::def::orbit](3_orbit.md#28_start/3_orbit::def::orbit), [28_start/1_data::def::action](1_data.md#28_start/1_data::def::action)

**Lemma (Conjugates and radicals).**
Write $n=O(K)$ for the strict upper bound in part 1 of [chains](2_chains.md#28_start/2_chains::lem::chains).

1. For $y\in B\cap Y^{X^{20}}$, fewer than $n$ tests $y^{g_j}$ with $g_j\in\mathscr S^n$ suffice on $B\cap Y^{X^{20}}$ to test centralization of $y^B$ in the action $\alpha$. In particular if $\alpha(y)\ne1$, some $g\in\mathscr S^n$ gives $\alpha([y,y^g])\ne1$.
2. For $J\le B$ and $z\in Y^{X^2}\cap\operatorname{Rad}J$, if $z^g\in J$ for every $g\in\mathscr S^{\lceil K^9\rceil}$ then $\alpha(z)=1$.

**Proof.**
1. **Propagation.** Apply [orbit_tests](../7_local/3_chains.md#7_local/3_chains::lem::orbit_tests) in $\alpha B$ to the images of $\mathscr S$, $\{y\}$ and $B\cap Y^{X^{30}}$ as alphabet, initial tests and candidates, with $m=n$ and $L=\lceil2X\rceil$. The log order is at most $X<L\log2$. The tests and the required conjugates of smaller candidates have $Y$-length at most $X^{20}+2(n+L)\nu_B<X^{30}<Q$. Hence [chains](2_chains.md#28_start/2_chains::lem::chains) provides the strict drop bound. If $y$ itself passes, its image generates an abelian normal subgroup under conjugation, trivial by part 2 of [orbit](3_orbit.md#28_start/3_orbit::lem::orbit).

2. **The radical.** Apply [radical_test](../7_local/3_chains.md#7_local/3_chains::lem::radical_test) with $H=B$, $A=\mathscr S$, $\beta=\alpha|_B$ and $m=n$. Part 1 of [orbit](3_orbit.md#28_start/3_orbit::lem::orbit) gives $B\cap Y^{X^2}\subseteq\mathscr S^{X^2}$. Since $\mathscr S^{X^{12}}\subseteq B\cap Y^{X^{20}}$ by $\nu_B X^{12}<X^{20}$, part 1 above gives the commutator criterion. $\blacksquare$

---

<a id="28_start/4_kernel::as::stuck"></a>`as::stuck` << [28_start/3_orbit::def::orbit](3_orbit.md#28_start/3_orbit::def::orbit), [28_start/1_data::def::trial](1_data.md#28_start/1_data::def::trial)

**Assumption (Passing without a transfer).**
Take a passing pair for which no transfer is possible. Use the class, witness and orbit action from the preceding construction.

---

<a id="28_start/4_kernel::lem::kernel"></a>`lem::kernel` << [as::stuck](#28_start/4_kernel::as::stuck), [28_start/1_data::def::action](1_data.md#28_start/1_data::def::action)

**Lemma (Agreement on short words).**
We have

$$
     \mathscr S^{e(.23)}\cap\ker\theta\subseteq\ker\alpha,
           \qquad h(V_1)\ge(1-o(1))f .
$$

**Proof.**

1. **Possible successor sets.** Suppose $\theta(x)=1$ and $\alpha(x)\ne1$ for some $x\in\mathscr S^{e(.23)}$. For a set $W\subseteq\mathscr S^{e(.23)+2n+4}$, where $n$ is as in [tests](#28_start/4_kernel::lem::tests), let

   $$
       Y'=\{1\}\cup
          \bigcup_{g\in\mathscr S^{\lceil K^{10}\rceil}}
                   (W\cup W^{-1})^g,\qquad H'=\langle Y'\rangle.
   $$

   We have $Y'\subseteq Y^{e(.24)}$. When $W\subseteq\ker\theta$, normality in $B$ gives $Y'\subseteq\ker\theta$. Then all of $Y'$ act trivially on $T_i$ and so, by [slow](3_orbit.md#28_start/3_orbit::lem::slow), on every coordinate in $C_1$. Thus $\alpha(H')$ centralizes $\alpha(c_1)\ne1$, giving the required witness for a transfer. If instead $\alpha(W)$ centralizes $\alpha(x^B)$, all conjugates used do so as well, and we can take $x$ as the witness.

   Indeed $\nu_B(e(.23)+2n+4+2\lceil K^{10}\rceil)\le e(.24)<Q^{.15}$, and both possible witnesses have $Y$-length at most $Q^{1/4}$.

   In either case $h(q_{H'} Y')\ge h(\alpha W)$ for nonempty $W$. Indeed any left difference of elements of $W$ in $\operatorname{Rad}H'$ has $Y$-length at most $X^2$, and all its $\mathscr S^{\lceil K^9\rceil}$-conjugates belong to $H'$. Apply part 2 of [tests](#28_start/4_kernel::lem::tests).

2. **When $f\ge K^3$.** Try $W=x^{\mathscr S^{n+1}}$, which is in $\ker\theta$. If $h(\alpha W)<f/K^{1.5}$, take one $s\in\mathscr S$ per value of $\alpha$ and record

   $$
                        \alpha\big((x^{g_j})^s\big)
   $$

   for the fewer than $n$ tests from [tests](#28_start/4_kernel::lem::tests) for $x^B$. Since $(x^{g_j})^s=x^{sg_j}\in W$, this costs at most $nf/K^{1.5}=o(f)$ in log size. Replace $W$ by the largest record class left divided by one of its members. Its elements have $\mathscr S$-length at most two and centralize the tested conjugates in the action. Hence they centralize $\alpha(x^B)$ there, and by [orbit](3_orbit.md#28_start/3_orbit::lem::orbit) we have $h(\alpha W)\ge f/2$.

   Either choice gives a witness and $h(\alpha W)\ge f/K^{1.5}$. The set $Y'$ is an auxiliary generating set in the original metric. By [records](2_chains.md#28_start/2_chains::lem::records) applied to its own action,

   $$
           f'\ge h(q_{H'}Y')-K^{1.2}
               \ge f/K^{1.5}-K^{1.2}\ge f/K^3 .
   $$

   This gives a transfer.

3. **When $f<K^3$.** Take $W=\{x\}$. If $A^+(H')\ne1$, then $\alpha_{H'}Y'$ generates a nonabelian group, so $f'\ge\log3>f/K^3$ and again there is a transfer. Otherwise $H'$ has no large section by [nesting](../25_comparison/4_restriction.md#25_comparison/4_restriction::lem::nesting) since $U^+(H')=\operatorname{Rad}H'$ is soluble, and $h(q_{H'}H')\le K^{1.2}$ by [records](2_chains.md#28_start/2_chains::lem::records). Consider

   $$
          A_j=\langle\alpha(x^{\mathscr S^j})\rangle
                    \qquad(0\le j\le\lceil K^4\rceil).
   $$

   If two consecutive groups agree, the first is a nontrivial normal subgroup of $\alpha B$. By the argument in part 2 of [orbit](3_orbit.md#28_start/3_orbit::lem::orbit) it contains a whole large factor. This gives a large section of $H'$ since $A_j\le\alpha H'$.

   Otherwise at each strict increase choose one conjugate with image outside the preceding group. Form products in the order chosen, using each once or omitting it. All $2^{\lceil K^4\rceil}$ images are distinct, by cancelling after the last different choice. Left differences of these products have $Y$-length at most $X^2$ and all their $\mathscr S^{\lceil K^9\rceil}$-conjugates belong to $H'$ since $\lceil K^4\rceil+\lceil K^9\rceil\le\lceil K^{10}\rceil$. By [tests](#28_start/4_kernel::lem::tests) the products also have distinct images in $q_{H'}H'$, contradicting its order bound.

Thus the kernel inclusion holds. Left differences in $\mathscr S$ have length at most two in these generators, and $\theta$ factors through $\alpha$. So $h(V_1)=h(\alpha\mathscr S)\ge f-O(\log K)=(1-o(1))f$ by [orbit](3_orbit.md#28_start/3_orbit::lem::orbit). $\blacksquare$
