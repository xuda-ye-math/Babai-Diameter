---
namespace: 22_caps/20_phases
imports:
  - ../4_sections/2_blocks.md
  - 13_measurements.md
  - 14_phase_samples.md
  - 17_decoding.md
  - 19_width.md
  - 1_windows.md
  - 2_local.md
  - 4_automorphisms.md
  - 6_refinement.md
  - 7_activity.md
  - 8_subgaussian.md
---

# Combining the central tests in one basis

Use detection data and nested windows<sup>[detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [windows](1_windows.md#22_caps/1_windows::def::windows)</sup> with the adjusted short dimension of [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons). Keep $a=\Gamma/E$ and $h(Y)=\log|Y|$. All group elements constructed here are measured by the short model.

---

<a id="22_caps/20_phases::def::output"></a>`def::output` << [22_caps/7_activity::def::activity](7_activity.md#22_caps/7_activity::def::activity), [22_caps/13_measurements::def::measurement](13_measurements.md#22_caps/13_measurements::def::measurement), [22_caps/13_measurements::def::shifts](13_measurements.md#22_caps/13_measurements::def::shifts), [22_caps/19_width::def::factors](19_width.md#22_caps/19_width::def::factors)

**Definition (Joint phase and column data).**
Use commuting $B$, symmetric $Y_0,\mathcal D$ and a family $\mathscr Y$ with centralizer activity at level $a$ relative to an initial local alphabet. Their elements belong to a common soluble subgroup, lie in $V_{r_*}$, and satisfy

$$
                   h(B)\ge a/3,\qquad
                   h(Y_0)\ge(1-O(\eta))\Gamma .
$$

There is a set $\mathcal Z\subseteq\mathcal D$ of at most $e^{O(W)}$ elements commuting with $\mathcal D$. In one orthonormal basis the following hold.

* The model on $B\cup\mathcal Z$ has diagonal unitary approximants $D_b$ of operator error at most $P^{-60}$. There are mutually orthogonal coordinate projections $P_a$ of ranks at most $e^{O(W)}$ with sum $\Pi$. Outside a set of at most $e^{-35W}d$ exceptional coordinates, every pair of coordinates belonging to $\Pi$ and $I-\Pi$ respectively has diagonal phases differing by at least $e^{-50W}$ in some $D_b$, $b\in\mathcal Z$.
* A measurement has cuts $R,Q,E_h,F$ satisfying the bounds in [cuts](13_measurements.md#22_caps/13_measurements::lem::cuts) and a distribution for testing the high subspace. There is a decomposition

  $$
    \begin{gathered}
       \Pi=V+B'+Z,\qquad V=V\Pi,\quad B'=\sum_a B'_a,\quad B'_a=B'P_a,\\
       \|V\|\le e^{100 W},\qquad \|B'\|+\|Z\|\le e^{\mathcal L_{1.49}},
                  \qquad \|Z\|_1\le d e^{-90W}.
    \end{gathered}
  $$

  The assertion of [width](19_width.md#22_caps/19_width::prop::width) holds for $B'_a$ on these blocks.
* For every $u\in\mathcal D$ we have

  $$
       \|[R,\widehat{\pi(u)}]_{\rm add}\|_2+
           \sum_{T_1\in\{V,B',Z,E_h\}}\|[T_1,\pi(u)]_{\rm add}\|_2
                                \le e^{-\mathcal L_{1.59}}\sqrt d .
  $$

  For every $p_0\in\partial B$ we have

  $$
    \|(\pi(p_0)-I)(I-\Pi)\|_2\le\sqrt{\gamma d}/100,\qquad
         \|FV(\pi(p_0)-I)\|_2\le e^{-100W}\sqrt d .
  $$

---

<a id="22_caps/20_phases::lem::separate"></a>`lem::separate` << [22_caps/14_phase_samples::def::input](14_phase_samples.md#22_caps/14_phase_samples::def::input), [22_caps/14_phase_samples::def::parameters](14_phase_samples.md#22_caps/14_phase_samples::def::parameters), [22_caps/13_measurements::def::measurement](13_measurements.md#22_caps/13_measurements::def::measurement)

**Lemma (Tests separating the active coordinates).**
At the input of [input](14_phase_samples.md#22_caps/14_phase_samples::def::input), write $v_i=1-|\mathbb E_\Psi\chi_i|^2$ with uniform labels. There is a threshold $\theta\in[1/100,2/100]$ for which the choice

$$
                  \delta_1=\sqrt{2-2\sqrt{1-\theta}}
$$

makes $\Pi$ the projection onto the coordinates with $v_i\ge\theta$, and gives the following assertion. With $C'$ sufficiently large in [prepare](14_phase_samples.md#22_caps/14_phase_samples::lem::prepare), take the measurement selected in [concentration](17_decoding.md#22_caps/17_decoding::prop::concentration).

One may choose a set $\mathcal Z$ of at most $e^{O(W)}$ group differences of the central labels, separating the two parts as in [output](#22_caps/20_phases::def::output), with scalar approximants on each of the original spaces. On $\mathcal Z$ and its inverses the commutator estimates of that definition hold.

**Proof.**
Averaging over $\theta$ gives a choice with

$$
             \#\{i:|v_i-\theta|\le e^{-40W}\}\le200 d e^{-40W}.
$$

The equivalence with $d_\mu(\chi_i,1)\ge\delta_1$ follows by taking square roots. Choose this threshold before the optimization.

After selecting the measurement use [shifts](13_measurements.md#22_caps/13_measurements::lem::shifts) on $\Psi_1$ to obtain $\Psi_2$ of further log loss $O(f e^{-C_h W}+1)$. Its differences have the cut estimates of [cuts](13_measurements.md#22_caps/13_measurements::lem::cuts), and those of [commute](19_width.md#22_caps/19_width::lem::commute) since the derivatives were restricted on $\Psi_1$. Passing to the model of group differences costs only $O(P^{-100})$ times the Hilbert–Schmidt norms of the operators, negligible by [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons) and [truncate](19_width.md#22_caps/19_width::lem::truncate).

The total log loss from $\Psi$ to $\Psi_2$ is at most $d e^{-(C'-1)W}$. By [moments](8_subgaussian.md#22_caps/8_subgaussian::lem::moments),

$$
      \sum_i|\mathbb E_{\Psi_2}\chi_i-\mathbb E_\Psi\chi_i|^2
                           \le4L_0 d e^{-(C'-1)W}
$$

using the original matching constant $L_0=e^{O(W)}$. Thus, choosing $C'$ sufficiently large, outside at most $de^{-40W}$ indices the means differ by at most $e^{-41W}$. Together with the indices near the threshold this gives at most $de^{-35W}$ exceptions. For nonexceptional indices on opposite sides the squared moduli of the new means differ by at least $e^{-40W}$.

Fix $y\in\Psi_2$ and write $\chi_i'=\bar\chi_i(y)\chi_i$. For every indicated pair $i,j$, we have $\mathbb E_{\Psi_2}|\chi_i'-\chi_j'|\ge e^{-40W}/2$ by comparing the moduli of the means. A uniform draw gives a difference at least $e^{-50W}$ with probability at least $e^{-40W}/8$. Take $\lceil e^{41W}\rceil$ independent draws. The sum of the failure probabilities over at most $d^2$ pairs is $o(1)$ since $\log d=O(K)$ and $\log K=o(W)$.

Fix a successful choice of differences with group values $\psi(y)^{-1}\psi(x)$ and diagonal approximants $Z_y^*Z_x$. If a value occurs more than once one may keep a representative, using the same argument with threshold $2e^{-50W}$ since any two approximants of the same value differ by $O(P^{-100})$. All phases are constant within the original spaces, so the separation holds in every choice of basis inside them. $\blacksquare$

---

<a id="22_caps/20_phases::prop::joint"></a>`prop::joint` << [def::output](#22_caps/20_phases::def::output), [22_caps/1_windows::def::windows](1_windows.md#22_caps/1_windows::def::windows)

**Proposition (Existence of joint phase and column data).**
Every system of nested windows admits joint phase and column data, with all group elements in $\langle Y_{\rm in}\rangle$.

**Proof.**

Put $\kappa=\sqrt\gamma/100$, $\epsilon_*=\kappa^2/100$, $J_*=\lceil4/\epsilon_*\rceil$. We give a construction with fewer than $J_*$ repetitions. Start with the alphabet from [prepare](2_local.md#22_caps/2_local::lem::prepare).

Maintain a local alphabet $\mathcal A$ with $h(\mathcal A)\ge(1-O(\eta))\Gamma$ and earlier commuting families $B_1,\ldots,B_j\subseteq\mathcal A$ central in $\langle\mathcal A\rangle$. Each was restricted on admission to have the matching bound for an approximating diagonal family. Initially there are none. Take the independent uniform product

$$
                \Psi=\prod_{h=1}^j B_h,\qquad
                \psi(x_1,\ldots,x_j)=x_1\cdots x_j .
$$

The empty product is a single label of value one.

1. **The common basis.** Use [local_blocks](2_local.md#22_caps/2_local::lem::local_blocks) in the alphabet $\mathcal A$, at $Z=P^{100}$ and base radius one, with the central subgroup generated by the earlier families. Its hypotheses hold by our choice of $C$ in [refine](6_refinement.md#22_caps/6_refinement::lem::refine). Every letter preserves each space up to unitary operator error $\le P^{-8000}$ and every earlier family has unitary scalar approximants on these spaces with error $\le P^{-7500}$.

   Take the label phases to be the products of the individual phases. Their error is at most $P^{-7000}$, since $J_*$ is fixed. Under changes to this new basis, the earlier matching bounds remain valid up to an absolute factor by [transport](8_subgaussian.md#22_caps/8_subgaussian::lem::transport), using $d^{3/2}P^{-7000}=o(1)$. The independent product then has matching constant $e^{O(W)}$ by that same lemma. This gives the input of [input](14_phase_samples.md#22_caps/14_phase_samples::def::input) with the threshold chosen by [separate](#22_caps/20_phases::lem::separate).

2. **The next central family.** Use [parameters](14_phase_samples.md#22_caps/14_phase_samples::def::parameters) with $C_D=C_m=100$. Choose $C_s$ sufficiently large to include all the word lengths in [active](7_activity.md#22_caps/7_activity::prop::active) and the differences of the resulting families. This can be done before the optimization.

   Indeed the length bounds there use only the fixed trace gap and derived length constant, the bounded number of enlargements and fixed starting lengths in [probe](7_activity.md#22_caps/7_activity::lem::probe) and [ranges](4_automorphisms.md#22_caps/4_automorphisms::def::ranges). A fixed number of repetitions still uses $\exp(O(W))$ words in the initial alphabet. In particular local alphabets remain in $V_{r_*}$ with their new fixed constants, since $\log r_*/W\to\infty$.

   Use [concentration](17_decoding.md#22_caps/17_decoding::prop::concentration) to obtain $\mathcal A_0$ and the measurement. Then $S=\partial\mathcal A_0$ satisfies

   $$
             h(S)\ge(1-\eta)h(\mathcal A),\qquad S\subseteq\mathcal A^2.
   $$

   It is a local alphabet with the inherited derived length bound. Apply [active](7_activity.md#22_caps/7_activity::prop::active) to it. Write $B_{\rm new}$ for the resulting commuting family, and use the corresponding $\mathcal D,\mathscr Y,Y_0$. In particular

   $$
         h(B_{\rm new})\ge a/2,\qquad
         h(Y_0)\ge(1-\eta)h(\mathcal A)-O_\gamma(a W_g).
   $$

   All these group values centralize the previous families, since they are words of $\mathcal A$. The new alphabet $\mathcal A^+$ consists of $\mathcal D$ together with the previous families and their inverses. It contains $Y_0$, $1$ and $B_{\rm new}$, and it centralizes all the previous families and $B_{\rm new}$.

   By [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons), $aW_g=o(\eta\Gamma)$, so the log size condition is maintained through the prescribed fixed number of steps. The derived length bound is inherited since $\langle\mathcal A^+\rangle\le\langle\mathcal A\rangle$.

   Take the same central subgroup construction for $\mathcal A^+$ now including $B_{\rm new}$. Use [restrict](8_subgaussian.md#22_caps/8_subgaussian::lem::restrict) on its phases on $B_{\rm new}$ with $c=10$ to choose $B_{j+1}$, of log loss $\le d e^{-10W}=o(a)$. The group tests remain valid at their original level, keeping $\mathscr Y$ and $\mathcal D$ unchanged as permitted by [activity](7_activity.md#22_caps/7_activity::def::activity).

3. **Stopping by the variance.** In the basis for $\mathcal A$ put

   $$
       M_0=\mathbb E_{\Psi}\pi(\psi(x)),\qquad
       M_1=\mathbb E_{b\in B_{j+1}}\pi(b),\qquad
                    q=\operatorname{tr}((I-\Pi)(I-M_1M_1^*)).
   $$

   Both means are contractions. If $q>\epsilon_* d$ replace the alphabet by $\mathcal A^+$, keeping $B_{j+1}$ as an additional central family with its new uniform law. In fact the potential $d-\|M_0\|_2^2$ increases by at least $\epsilon_*d/2$. To prove this, the definition of $\Pi$ and the diagonal approximations give

   $$
             M_0^*M_0\ge (1-\theta)(I-\Pi)-3P^{-7000} I.
   $$

   The mean of the augmented independent product is within $P^{-C}$ of $M_0M_1$ in operator norm. Thus the increase is

   $$
          \operatorname{tr}(M_0^*M_0(I-M_1M_1^*))+O(dP^{-C})
                             \ge(1-\theta)q-O(dP^{-7000}).
   $$

   This argument uses the original independent law of $\Psi$ each time. Restrictions of that product for taking measurements are discarded before the next repetition. Since the potential is between zero and $d$, we reach $q\le\epsilon_*d$ in the asserted number of repetitions.

   At this stage $q=\mathbb E_b\|(I-\Pi)(\pi(b)-M_1)\|_2^2$. Retain as $B$ at least half of $B_{j+1}$ on which the norm is at most $\sqrt{2\epsilon_*d}$. Thus $h(B)\ge a/3$. Each $\pi(b)$ has a unitary approximation of error at most $P^{-7000}$ preserving every old space by writing it in the old alphabet. Hence for $p_0=b^{-1}c$ with $b,c\in B$,

   $$
            \|(\pi(p_0)-I)(I-\Pi)\|_2
                  \le(2\sqrt{2\epsilon_*}+o(1))\sqrt d
                  \le\kappa\sqrt d .
   $$

   Here local multiplication and the approximations move $I-\Pi$ from the left to the right in $\pi(c)-\pi(b)$.

4. **Final tests and operators.** Take $\mathcal Z$ from [separate](#22_caps/20_phases::lem::separate), adjoining it and its inverses to $\mathcal D$. Its elements centralize everything in $\mathcal D$ by their construction in the earlier center, and $\partial B$ and the family of tests retain the centralizer activity. All words here can be measured in the initial local alphabet, including the additional tests. Take $V,B',Z$ as in [factors](19_width.md#22_caps/19_width::def::factors).

   Their bounds and the restriction for selected blocks follow from [truncate](19_width.md#22_caps/19_width::lem::truncate) and [width](19_width.md#22_caps/19_width::prop::width). On the original $\mathcal D$ the commutators with $V,B',Z$ are bounded by [commute](19_width.md#22_caps/19_width::lem::commute) since the letters are products of differences in $\mathcal A_0$.

   The assertions for $R,E_h$ and $FV(\pi(p_0)-I)$ follow from [concentration](17_decoding.md#22_caps/17_decoding::prop::concentration) on those products. On the added tests use [separate](#22_caps/20_phases::lem::separate). All stipulated bounds follow with the relaxed exponent $1.59$.

   It remains to diagonalize $B$ inside the old spaces. The preserving approximants just used have pairwise additive commutators of operator norm at most $2P^{-1000}$ by exact commutation in $T$ and the model bounds. Apply the splitting argument of [diagonal_approximation](../4_sections/2_blocks.md#4_sections/2_blocks::lem::diagonal_approximation) separately within each old space at parameter $P$. That argument requires only this additive commutator bound and dimension at most $P^3$.

   The resulting diagonal approximants on $B$ have error at most $2P^{-340}$. It suffices to use the existing approximants on $\mathcal Z$, which are scalar on the old spaces, also on any overlap with $B$. All the block projections are preserved, and the separation still holds by [separate](#22_caps/20_phases::lem::separate). This proves the proposition. $\blacksquare$
