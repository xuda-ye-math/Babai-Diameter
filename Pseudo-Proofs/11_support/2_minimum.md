---
namespace: 11_support/2_minimum
imports:
  - ../1_foundations/1_notation.md
  - ../7_local/2_trace.md
  - ../7_local/3_chains.md
  - 1_counting.md
---

# Minimum support on two word scales

We count all elements of a given support bound by separating them successively at dyadic distances. A short list of conjugates detects every possible conjugating element in a smaller word ball. Comparing the two counts gives a minimum support bound.

---

<a id="11_support/2_minimum::as::window"></a>`as::window` << [11_support/1_counting::as::single](1_counting.md#11_support/1_counting::as::single), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Assumption (Trace gap on one classical factor).**
Use [single](1_counting.md#11_support/1_counting::as::single) and the ambient scale<sup>[scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)</sup> $X\ge\log|T|$ with $X\to\infty$ and $N\le X$. Write $K=\log X$ and $\lambda=\log K$. Suppose there is a local unitary model<sup>[model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)</sup> on $B_R$ of dimension $d\le X^3$, error at most $X^{-1000}$ and fixed trace gap<sup>[trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)</sup> $0<\gamma<1$. Put $m=\log(2d)$. The gap is for the real part of the normalized trace.

---

<a id="11_support/2_minimum::lem::dyadic_count"></a>`lem::dyadic_count` << [11_support/1_counting::as::single](1_counting.md#11_support/1_counting::as::single)

**Lemma (Counting under a growth bound).**
Use [single](1_counting.md#11_support/1_counting::as::single). Fix $\tau=1/1000$. Suppose $s\ge t_0$ and

$$
              H(t)\le (t/s)^\tau H(s)\qquad(s\le t\le 10N^2s).
$$

Then for $1\le r\le N$, writing $a=r/N$, we have

$$
       \log|\{x\in B_{3s}:p(x)\le r\}|
               \ll a^{1-\tau}\log(\mathrm e/a)\,H(s).
$$

**Proof.**
If $a>1/200$, the estimate follows by applying the growth bound at $3s$. Otherwise put

$$
         r_i=2^{-i}r,\qquad s_i=3\cdot2^i s,\qquad
         \mathcal C_i=\{x\in B_{s_i}:p(x)\le r_i\}.
$$

Run through $i=0,1,\ldots$ until the first index with $r_i<1$, where $\mathcal C_i=\{1\}$. At each earlier index take a maximal subset $\mathcal A_i\subseteq\mathcal C_i$ with distinct points at projective distance greater than $r_i/2$, using distance $p(y^{-1}x)$. By maximality every $x\in\mathcal C_i$ has $y\in\mathcal A_i$ with $p(y^{-1}x)\le r_i/2$. Since $y^{-1}x\in B_{2s_i}$, this gives

$$
            |\mathcal C_i|\le|\mathcal A_i|\,|\mathcal C_{i+1}|.
$$

The separation is at least $u_i=\max(1,r_i/2)$. Take $L_i=\lfloor N/(100r_i)\rfloor\ge2$. Then $L_i r_i\le N/100$, $1/L_i\le200r_i/N$ and the radius for [separated_count](1_counting.md#11_support/1_counting::lem::separated_count) is bounded by

$$
      L_i(s_i+2t_0)\le 5a^{-1}4^i s\le 5N^2s.
$$

The last inequality uses $2^i\le r$ and $r\le N$. The counting lemma and the growth bound give

$$
 \begin{aligned}
        \log|\mathcal A_i|
          &\ll (r_i/N)\log(2N/u_i)(5a^{-1}4^i)^\tau H(s)\\
          &\ll a^{1-\tau} 2^{-(1-2\tau)i}
                       \big(\log(\mathrm e/a)+i\big)H(s).
 \end{aligned}
$$

Sum over the indices, using convergence of the geometric series and its first moment. $\blacksquare$

---

<a id="11_support/2_minimum::lem::support_test"></a>`lem::support_test` << [as::window](#11_support/2_minimum::as::window)

**Lemma (A bounded list of conjugates detects small support).**
Assume [window](#11_support/2_minimum::as::window). For $v\ge1$, suppose either $R\ge vX^{3010}$, or $R\ge vX^{12}$ and $m=o(K)$. For every $1\ne x\in B_v$, set $a=p(x)/N$. Then

$$
                1\ll_\gamma m\,a^{999/1000}\log(\mathrm e/a).
$$

**Proof.**

1. **Choose a radius.** Put $s_0=v X^6$ and $\tau=1/1000$. In the first case maximize $H(z)z^{-\tau}$ over integers $z\ge\lceil s_0\rceil$. A maximum exists because $H(z)\le X$ and $H(\lceil s_0\rceil)\ge\log 2$. Its location $s$ satisfies

   $$
      s\le \lceil s_0\rceil(X/\log 2)^{1/\tau}
                      \le s_0 X^{2000}.
   $$

   In the second case maximize over $\lceil s_0\rceil\le z\le\lfloor s_0 X^5\rfloor$. Throughout this interval $2z\le R$. For distinct $g,h\in B_z$, writing $\pi$ for the model, the trace gap gives

   $$
      \|\pi(g)-\pi(h)\|
       \ge\|I-\pi(g^{-1}h)\|-X^{-1000}
       \ge \sqrt{2\gamma}-X^{-1000}.
   $$

   The second inequality follows by averaging the squared singular values of $I-\pi(g^{-1}h)$. In the real normed space of complex matrices, balls of radius $\sqrt{\gamma}/4$ about these unitaries are disjoint and lie in the ball of radius $1+\sqrt{\gamma}/4$ about zero. Volume comparison in dimension $2d^2$ gives $H(z)\ll_\gamma d^2$. Comparing the maximum with the first point gives $s\le s_0\exp(O_\gamma(m))=s_0X^{o(1)}$.

   In both cases $s\ge t_0$ and $s X^4\le R$ for all sufficiently large $X$. The maximization interval includes all integers between $s$ and $10N^2s$. Taking integer parts extends the resulting bound to real radii,

   $$
            H(t)\le(t/s)^\tau H(s)\qquad(s\le t\le10N^2s).
   $$

2. **Select tests.** All conjugates of $x$ by words of length at most $\lceil2X\rceil$ belong to $B_s$. They generate $T$ by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation). Their common centralizer is trivial. Starting with no tests, choose a new conjugate whenever it strictly decreases the intersection of the current centralizer with $B_{2s}$. Unless this intersection is trivial, a further choice is possible.

   At each strict decrease take a witness in $B_{2s}$ centralizing the previous tests but failing to centralize the new one. By [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) the process uses at most $O_\gamma(m)$ tests. Indeed both tests and witnesses have length at most $2s$, and the radius required for the forbidden chain is $O_\gamma((1+m)s)\le sX^4$. The model error is $o(\gamma)$.

3. **Count records.** Call the chosen tests $x_1,\ldots,x_l$. The map

   $$
            y\longmapsto (yx_i y^{-1})_{i=1}^l
                      \qquad(y\in B_s)
   $$

   is injective because equal records put the quotient of the two inputs in their common centralizer in $B_{2s}$. Each entry belongs to $B_{3s}$ and has support $p(x)$. By [dyadic_count](#11_support/2_minimum::lem::dyadic_count),

   $$
        H(s)\ll_\gamma m\,a^{1-\tau}\log(\mathrm e/a)\,H(s).
   $$

   Cancel $H(s)>0$ to obtain the claim. $\blacksquare$

---

<a id="11_support/2_minimum::cor::short_support"></a>`cor::short_support` << [as::window](#11_support/2_minimum::as::window)

**Corollary (Small model dimension).**
Under [window](#11_support/2_minimum::as::window), suppose $v\ge1$, $R\ge vX^{12}$ and $\log(2d)=O(\lambda^{110})$. For all sufficiently large $X$,

$$
                     p(x)\ge N\lambda^{-1100}
                              \qquad(1\ne x\in B_v).
$$

**Proof.**
Here $m=o(K)$. The function $a^{999/1000}\log(\mathrm e/a)$ is increasing for $0<a\le1/2$, as differentiation shows. At $a=\lambda^{-1100}$ its product with $m$ is $O(\lambda^{110-1100\cdot .999}\log\lambda)=o(1)$. Smaller positive values of $a$ are therefore excluded by [support_test](#11_support/2_minimum::lem::support_test). $\blacksquare$

---

<a id="11_support/2_minimum::cor::long_support"></a>`cor::long_support` << [as::window](#11_support/2_minimum::as::window)

**Corollary (A long word ball).**
Under [window](#11_support/2_minimum::as::window), suppose $v\ge1$ and $R\ge vX^{4000}$. For all sufficiently large $X$,

$$
                      p(x)\ge N K^{-1.01}
                                \qquad(1\ne x\in B_{vX^6}).
$$

**Proof.**
Apply [support_test](#11_support/2_minimum::lem::support_test) with the input radius $vX^6$. The required model radius is at most $vX^{3016}$. Now $m=O(K)$ and, at $a=K^{-1.01}$,

$$
          m\, a^{999/1000}\log(\mathrm e/a)
                \ll K^{1-1.01\cdot .999}\log K=o(1).
$$

The same estimate holds below this value of $a$ by monotonicity on $(0,1/2]$. This proves the bound. $\blacksquare$
