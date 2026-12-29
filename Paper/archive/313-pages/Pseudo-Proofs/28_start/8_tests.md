---
namespace: 28_start/8_tests
imports:
  - 1_data.md
  - 2_chains.md
  - 3_orbit.md
  - 4_kernel.md
  - 6_models.md
  - 7_soluble.md
  - ../9_commuting/1_diagonal.md
  - ../13_moments/1_tests.md
  - ../13_moments/3_detection.md
  - ../17_extraction/1_commuting.md
  - ../23_soluble/3_exclusion.md
  - ../25_comparison/4_restriction.md
---

# Centralizers and moment tests on the orbit

At high volume the first moment test produces a soluble set in a short ball. A second test applies to commuting words extracted from that set. At low volume one test suffices, once the small radical quotient has been controlled.

---

<a id="28_start/8_tests::lem::soluble"></a>`lem::soluble` << [28_start/6_models::def::ranges](6_models.md#28_start/6_models::def::ranges), [28_start/4_kernel::as::stuck](4_kernel.md#28_start/4_kernel::as::stuck)

**Lemma (Soluble samples).**
Let $\varnothing\ne Z\subseteq V_{e(.46)}$ generate a soluble group. Put $W_d=\log(2d_M)$.

1. In both ranges $\operatorname{dl}\langle Z\rangle=o(\log M)$ and $W_d\to\infty$.
2. In the low range
   $$
           h(Z)\ll f/K^{.473},\qquad
           W_d=O(K^{.472}),\qquad W_d^2=o(f).
   $$
3. In the high range $h(Z)<f/K^{.12}$.

**Proof.**

1. **Derived length and packing.** Put $s=e(.46)$. In the long model of [models](6_models.md#28_start/6_models::lem::models) use [count](7_soluble.md#28_start/7_soluble::lem::count) with $P=X$ and base radius $s$. We have $h(L)\le X$, $sX^{300}<X^{c_2+1000}$, $d_X\le X^3$ and the derived length hypothesis follows from the order bound. Thus

   $$
             \operatorname{dl}\langle Z\rangle
                  \ll\log(2d_X)=O(K^{.525})=o(\log M).
   $$

   In the intermediate model of dimension $d=d_M$, the images of $V_1$ have mutual operator distances at least $10^{-5}$ by applying the model rules to left differences. Disjoint balls of radius $10^{-6}$ about them fit in the ball of radius two in the real normed space of dimension $2d^2$. Comparing volumes gives

   $$
                f\ll h(V_1)\ll d^2
   $$

   by [kernel](4_kernel.md#28_start/4_kernel::lem::kernel). In particular $W_d\to\infty$ since $f\to\infty$.

2. **Two shorter scales.** In the low range use [count](7_soluble.md#28_start/7_soluble::lem::count) with $P=M$, then $P=M_0$, both at the same $s$. The volumes are bounded by [volume](6_models.md#28_start/6_models::lem::volume). Both domains include $V_{sP^{300}}$, since $s\le M_0<M$ and $a>405$. The dimensions are $P^{o(1)}$ at their respective scales and the errors at most $P^{-1000}$ by [models](6_models.md#28_start/6_models::lem::models). The first application gives

   $$
             \operatorname{dl}\langle Z\rangle
                    \ll W_d=O(K^{.472})=o(\log M_0),
   $$

   allowing the second, which gives $h(Z)\ll d_0$. Since $f\gg K^{.474}$ by [orbit](3_orbit.md#28_start/3_orbit::lem::orbit), we have $d_0\ll 1+f/K^{.473}\ll f/K^{.473}$. Moreover $W_d=O(\log(2f)+K^{.085})$ by [models](6_models.md#28_start/6_models::lem::models), so $W_d^2=o(f)$.

3. **High volume.** Apply [starter](../23_soluble/3_exclusion.md#23_soluble/3_exclusion::thm::starter) to $L$ with $F=f$ and balls $\widetilde V_t=V_{st}$. The first ball generates, $h(L)\le X$ and $\operatorname{Rad}L=1$ by [orbit](3_orbit.md#28_start/3_orbit::lem::orbit). We have

   $$
          K^{.472}<\log F\le K^{.525},\qquad
          h(\widetilde V_{e(.47)})\le2F,\qquad
          h(\widetilde V_{M^{500}})\le M
   $$

   by [volume](6_models.md#28_start/6_models::lem::volume). The intermediate model has $d_M\le F e(.09)$, since $\log(2+d_M/f)=O(K^{.085})$. Its error is at most $M^{-1000}$, and its absolute trace gap gives a fixed real trace gap. Its domain contains $\widetilde V_{M^{4C_{\rm soc}+1700}}$ since $s<M$. Part 1 gives the remaining derived length bound, yielding the assertion. $\blacksquare$

---

<a id="28_start/8_tests::lem::centralizers"></a>`lem::centralizers` << [28_start/6_models::def::ranges](6_models.md#28_start/6_models::def::ranges), [28_start/4_kernel::as::stuck](4_kernel.md#28_start/4_kernel::as::stuck), [28_start/1_data::def::trial](1_data.md#28_start/1_data::def::trial)

**Lemma (Centralizers of short elements).**
Let $1\le r\le e(.20)$ and $1\ne y\in V_r$. Write $\mathcal E=C_L(y)\cap V_r$. Then

$$
       h(\mathcal E)\le f/K^\vartheta,\qquad
       \vartheta=
       \begin{cases}
            .4725 &\text{in the low range},\\
            .117  &\text{in the high range}.
       \end{cases}
$$

In the high range there is also a set $Z\subseteq V_{2r}$ generating a soluble group with $h(Z)\ge h(\mathcal E)-f/K^3-K^{1.2}$.

**Proof.**

1. **Lifting actual words.** Take one lift $x$ of $y$ and one lift of each element of $\mathcal E$, all in $\mathscr S^{\lfloor r\rfloor}$. Let $\widehat{\mathcal E}$ be the latter set. Put $Y'=\widehat{\mathcal E}\cup\widehat{\mathcal E}^{-1}\cup\{1\}$ and $H'=\langle Y'\rangle$. Then $\alpha(x)\ne1$. Each commutator of $x$ with a letter of $Y'$ lies in $\ker\theta$ and has $\mathscr S$-length at most $4r<e(.23)$, so belongs to $\ker\alpha$ by [kernel](4_kernel.md#28_start/4_kernel::lem::kernel).

   Since $Y'\subseteq Y^{e(.24)}$ and $x\in Y^{Q^{1/4}}$, the absence of a transfer forces $h(\alpha_{H'}Y')<f/K^3$. Take a largest $\alpha_{H'}$ fiber $\widehat{\mathcal E}_0$ within $\widehat{\mathcal E}$, choose $x_0$ in it and let

   $$
       J=\langle x_0^{-1}\widehat{\mathcal E}_0\rangle,\qquad
       E_0=\theta(x_0^{-1}\widehat{\mathcal E}_0),\qquad
       J_0=\theta J=\langle E_0\rangle .
   $$

   The original choice of lifts was injective under $\theta$, so $h(E_0)\ge h(\mathcal E)-f/K^3$. We have $J\le\ker\alpha_{H'}$, which has no large section by [nesting](../25_comparison/4_restriction.md#25_comparison/4_restriction::lem::nesting). Applying [records](2_chains.md#28_start/2_chains::lem::records) to $J$ with the displayed generators symmetrized and with identity gives

   $$
                 h(q_{J_0}J_0)\le h(q_JJ)\le K^{1.2}.
   $$

   Indeed these generators have $S$-length at most $2\nu_B r X^2\le X^{120}$, and $\theta(\operatorname{Rad}J)$ is soluble and normal in $J_0$.

2. **Two uses of a soluble set.** In $E_0$ choose a largest fiber of $q_{J_0}$. Left divide by one member to obtain $Z\subseteq\operatorname{Rad}J_0$. The translation by $\theta(x_0)^{-1}$ cancels in differences, so $Z\subseteq V_{2r}$. Hence

   $$
              h(\mathcal E)\le f/K^3+h(q_{J_0}J_0)+h(Z).
   $$

   This gives the additional conclusion and, by [soluble](#28_start/8_tests::lem::soluble), the high bound since $f/K^3+K^{1.2}+f/K^{.12}\le f/K^{.117}$.

   In the low range apply [tiny](7_soluble.md#28_start/7_soluble::lem::tiny) to $J_0$ with $E_0$, its inverses and identity. The resulting soluble sample belongs to $V_{2r e(.43)}\subseteq V_{e(.46)}$ since $4r<e(.23)$. Another application of [soluble](#28_start/8_tests::lem::soluble) gives

   $$
       h(q_{J_0}J_0)\ll f(\log K)^2/K^{.473},\qquad
       h(\mathcal E)\le f/K^3+O(f(\log K)^2/K^{.473})\le f/K^{.4725}.
   $$

   This proves both bounds. $\blacksquare$

---

<a id="28_start/8_tests::lem::transfer"></a>`lem::transfer` << [28_start/1_data::def::trial](1_data.md#28_start/1_data::def::trial), [28_start/1_data::as::failure](1_data.md#28_start/1_data::as::failure), [13_moments/1_tests::as::screen](../13_moments/1_tests.md#13_moments/1_tests::as::screen)

**Lemma (A passing pair admits a transfer).**
For all sufficiently large parameters, every passing pair admits a transfer.

**Proof.**
Suppose otherwise along a subsequence. We have the orbit models of [models](6_models.md#28_start/6_models::lem::models). Use one of the two ranges throughout by taking a further subsequence.

1. **Nearly constant volume.** In the sequence

   $$
           1,e(.12),e(.12)^2,\ldots,e(.12)^{\lceil K^{.01}\rceil}
   $$

   every radius is less than $e(.14)$. The log sizes of the balls start at $(1-o(1))f$ or more by [kernel](4_kernel.md#28_start/4_kernel::lem::kernel) and end at most $2f$ by [volume](6_models.md#28_start/6_models::lem::volume). Since the number of steps tends to infinity, two consecutive radii $p,q$ satisfy

   $$
               f_*=h(V_p)\ge(1-o(1))f,\qquad
               h(V_q)=(1+o(1))f_*.
   $$

   For the moment tests below use balls $\widetilde V_t=V_{ut}$ where $p\le u$ and $uW^6\le q$. Their log volumes at $1,W^6$ are both $(1+o(1))f_*$. Use $\pi_M$ throughout. It has fixed absolute trace gap and operator error at most $M^{-a}\le\exp(-100W)$ for all the parameters below, since $W=O(K^{.525})$.

2. **Test at the dimension scale.** Take $W=W_d=\log(2d_M)$ and $u=p$. We have $W_d\to\infty$ by [soluble](#28_start/8_tests::lem::soluble), $pW_d^6<q$ and $W_d^2=o(f_*)$. The last estimate in the low range follows from the same lemma, and in the high range from $\log f>K^{.472}$.

   In the low range [centralizers](#28_start/8_tests::lem::centralizers) gives the remaining condition in [screen](../13_moments/1_tests.md#13_moments/1_tests::as::screen) with $\Gamma=f/K^{.4725}=o(f_*/W_d)$, using $W_d=O(K^{.472})$. Part 2 of [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection) gives a contradiction.

   In the high range put

   $$
         u_1=p\lceil K^{10}\rceil,\qquad
         u_2=2u_1e(.10),\qquad W_0=K^{.110}.
   $$

   We have $pW_d^6\le u_1$ and $u_2 W_0^6<q$ since $q/p=e(.12)$. If every nonidentity element in $V_{u_1}$ had centralizer there of log size at most $f/K^2=o(f_*/W_d)$, part 2 of [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection) would again give a contradiction. Thus some such centralizer exceeds this bound.

3. **Commuting words.** The additional conclusion of [centralizers](#28_start/8_tests::lem::centralizers) gives a set $Z\subseteq V_{2u_1}$ generating a soluble group with

   $$
          b_Z=h(Z)> f/K^2-f/K^3-K^{1.2}\ge f/(2K^2).
   $$

   Use [local](../17_extraction/1_commuting.md#17_extraction/1_commuting::lem::local) with balls $V_{2u_1t}$. The derived length is $o(\log M)$ by [soluble](#28_start/8_tests::lem::soluble), and [volume](6_models.md#28_start/6_models::lem::volume) bounds $h(V_{2u_1 M^{500}})$ by $M$. The model $\pi_M$ covers $V_{2u_1 M^{400}}$ with the required dimension, error and trace gap. Also $b_Z\ge(\log M)^5$ and

   $$
      L_*=\log\big((\log M)^4(2+d_M/b_Z)\big)=O(K^{.085})=o(\log M)
   $$

   by the bound for $d_M/f$. The length factor $\exp(O(L_*))$ is at most $e(.10)$. Thus there is a pairwise commuting set $A\subseteq V_{u_2}$ with

   $$
             h(A)\gg b_Z/\log^2(2+d_M/b_Z)\gg f/K^3.
   $$

4. **Test at the smaller scale.** Take $W=W_0$ and $u=u_2$. We have $W_0^2=o(f_*)$ and [centralizers](#28_start/8_tests::lem::centralizers) gives $\Gamma=f/K^{.117}=o(f_*/W_0)$. Part 1 of [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection) yields a state $\rho$ with

   $$
          |\operatorname{tr}(\rho\pi_M(z))|\le 2\exp(-W_0)
                            \qquad(1\ne z\in V_{2u_2}).
   $$

   This covers all nonidentity left differences in $A$. Use [gram](../9_commuting/1_diagonal.md#9_commuting/1_diagonal::cor::gram) with size parameter $M$. We have $A\cup A^2\cup A^{-1}A\subseteq V_{2u_2}$, $d_M\le M^4$ and error at most $M^{-100}$. Hence

   $$
          h(A)\ll(1+d_M\exp(-2W_0))\log(2d_M)=o(f/K^3),
   $$

   since $\log(2+d_M/f)=O(K^{.085})=o(W_0)$ and $\log f>K^{.472}$. This contradicts the commuting set bound. Both ranges are excluded. $\blacksquare$
