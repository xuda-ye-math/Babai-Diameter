---
namespace: 14_orders/4_retained
imports:
  - ../1_foundations/1_notation.md
  - ../4_caps/2_conjugacy.md
  - ../8_moments/1_tests.md
  - ../8_moments/3_detection.md
---

# A retained difference with a large centralizer

We keep the original law of the difference of two uniform samples. The first bound on the centralizer uses a dimension obstruction. A bound on the probability of a specified order can then improve the estimate for the very same group element.

---

<a id="14_orders/4_retained::prop::retained"></a>`prop::retained` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [4_caps/2_conjugacy::def::kernel](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::def::kernel)

**Proposition (One difference for both estimates).**
Let $W\to\infty$ through integers. Let $(V_s)$ be increasing balls in a finite group $Q$, and suppose

$$
    A=V_1,\qquad F=\log |A|,\qquad W^2=o(F),\qquad
    \log|V_{W^{300}}|=F+o(F).
$$

Let $\pi:V_{W^{22}}\to\mathrm U(d_1)$ preserve the identity and inversion. Suppose $w_1=\log(2d_1)\to\infty$ and $w_1\le C W$ for a fixed $C$. For fixed $0<\alpha<1$ assume

$$
 \begin{aligned}
  d_1^{-1/2}\|\pi(y)\pi(z)-\pi(yz)\|_2&\le e^{-100w_1}
                  &&(y,z,yz\in V_{W^{22}}),\\
  d_1^{-1}|\operatorname{tr}\pi(z)|&\le 1-\alpha
                  &&(1\ne z\in V_2).
 \end{aligned}
$$

Let $\nu$ be the law of $U^{-1}U'$ for independent uniform $U,U'$ on $A$. For each integer $t\ge1$ and each $1\ne x\in V_2$ put

$$
    p_t=\Pr(\operatorname{ord}(U^{-1}U')=t),\qquad
    \Gamma(x)=\log|C_Q(x)\cap V_{\lceil W^9\rceil}|.
$$

Take $n=\lceil W^7\rceil$ and choose $b$ minimizing $\log(|V_{b+2}|/|V_b|)$ over $b=1+2i$ for integers $0\le i<n$. Set $B=V_b$ and $M_1=|AB^{-1}A^{-1}|/|B|$. Retain the nonidentity $x\in A^{-1}A$ with

$$
     N_x=M_1\sum_{g\in B}\nu(g^{-1}xg)\ge1/2 .
$$

Then $\log M_1=o(F/W^7)$. For all sufficiently large parameters the retained set is nonempty, and any $x$ maximizing $\Gamma$ on it satisfies

$$
     \Gamma(x)\gg_{\alpha,C}F/W,\qquad
     p_{\operatorname{ord}x}\ge \frac{e^{-\Gamma(x)}}{2M_1}.
$$

In particular, if $p_t\le\exp(-cF/t)$ throughout $2\le t\le W$ for a fixed $c>0$, then the same $x$ satisfies

$$
          \Gamma(x)\gg_{\alpha,C,c}\frac{F}{\min(W,\operatorname{ord}x)}.
$$

**Proof.**

1. **Choice of sets and error scale.**
   Apply [screen](../8_moments/1_tests.md#8_moments/1_tests::as::screen) with $w=w_1$, $H=F$, $L=W^{22}$, $a_0=d_1$ and the stated $n$. Indeed $w_1^2=o(F)$, $n\ge\lceil w_1^2\rceil$ and $20n^2\le W^{22}$ eventually, and the volume estimate at $W^{300}$ implies the one at $L$ by monotonicity. The normalized error bound applies to vectors of bounded density by [density](../8_moments/1_tests.md#8_moments/1_tests::def::density).

   With the chosen $b$ take $r$ and $D=V_r$ by the second minimization in [retained](../8_moments/1_tests.md#8_moments/1_tests::def::retained). The kernel and retained set $\mathcal X$ are exactly those of the statement, since their definitions in [kernel](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::def::kernel) are independent of $D$. The estimate in [kernel_bounds](../8_moments/1_tests.md#8_moments/1_tests::lem::kernel_bounds) gives

   $$
         0\le\log M_1\le\log(M_1 M_2)=o(F/n)=o(F/W^7)
   $$

   without using any centralizer bound.

2. **Dimension obstruction for the retained set.**
   We have $2b\le 4n-2\le\lceil W^9\rceil$ eventually. Thus $BB^{-1}\subseteq V_{\lceil W^9\rceil}$ and $\log c_B(x)\le\Gamma(x)$ for every $x\in\mathcal X$. If along a subsequence the maximum of $\Gamma$ over $\mathcal X$, taken as zero for an empty set, were $o(F/W)$, we would have

   $$
       \max_{x\in\mathcal X}\log c_B(x)=o(F/w_1)
   $$

   since $w_1/W\le C$. This gives [fibers](../8_moments/1_tests.md#8_moments/1_tests::as::fibers) on that subsequence. The state $I/d_1$ has density one and the fixed coefficient gap on $\mathcal X\subseteq V_2\setminus\{1\}$. Part 2 of [detection](../8_moments/3_detection.md#8_moments/3_detection::thm::detection) contradicts $w_1=\log(2d_1)$. This uses no bound on the centralizers of the discarded differences.

   Hence the maximum is bounded below by a positive multiple of $F/W$. The multiple can depend just on $\alpha,C$. Indeed, otherwise one could choose instances with the ratio of the maximum to $F/W$ tending to zero while $W,w_1\to\infty$ and both $W^2/F$ and $\log(|V_{W^{300}}|/|V_1|)/F$ tend to zero. This would give the same contradiction. In particular the retained set is eventually nonempty.

3. **Returning to the original probability.**
   Fix a maximizing $x$ and let $t=\operatorname{ord}x$. Every conjugate has order $t$. Part 2 of [three_sets](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::lem::three_sets) applied to the set of all elements of order $t$ yields

   $$
      \tfrac12\le N_x
          = M_1\sum_{g\in B}\nu(g^{-1}xg)
          \le M_1 c_B(x)p_t\le M_1 e^{\Gamma(x)}p_t .
   $$

   This proves the claimed probability bound with the unconditional law $\nu$. Under the additional order hypothesis, if $2\le t\le W$ then

   $$
      \Gamma(x)\ge cF/t-\log(2M_1)\ge cF/(2t)
   $$

   eventually, since $F/W\to\infty$ and $\log M_1=o(F/W^7)$. For $t>W$ the dimension estimate suffices, and $t=1$ is excluded by retention. $\blacksquare$
