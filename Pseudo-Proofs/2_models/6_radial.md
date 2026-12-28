---
namespace: 2_models/6_radial
imports:
  - 1_window.md
  - 2_selection.md
  - 3_walk.md
  - 4_smoothing.md
  - 5_transfer.md
  - ../1_foundations/1_notation.md
---

# Radial concentration and separated displacements

A bound on every directional second moment will control the probability of hitting a small ball. The principal directions may rotate at every step.

---

<a id="2_models/6_radial::lem::radial"></a>`lem::radial` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Hitting a ball).**
Let $Y_j$, $0\le j\le M$, be a martingale in a finite-dimensional real Hilbert space with increments $\xi_j$. Write $\mathbb E_{j-1}$ for expectation conditional on the past. Suppose $p\ge128$, $B_0\ge1$, and almost surely

$$
 \|\xi_j\|\le B_0,\qquad \mathbb E_{j-1}\|\xi_j\|^2=1,\qquad
               \|\mathbb E_{j-1}\xi_j\xi_j^*\|\le 1/p .
$$

For $a=p/256$ and $s_0\ge2^{16}p^2 B_0^2$, every fixed vector $q$ and radius $R_0\ge0$ satisfy

$$
 \Pr(\|Y_M-q\|\le R_0)
     \le \left(\frac{s_0}{s_0+M}\right)^a
              (1+R_0^2/s_0)^{2a}.
$$

**Proof.**
Put $F_s(y)=s^a(s+\|y\|^2)^{-2a}$ for $s\ge s_0$. At one step set $y=Y_{j-1}-q$ and write

$$
       D_s=s+\|y\|^2,\qquad
       z=\frac{2\langle y,\xi_j\rangle+\|\xi_j\|^2}{D_s}.
$$

Then $|z|\le B_0/\sqrt s+B_0^2/s\le1/(128p)$ by $2\sqrt s\|y\|\le D_s$. On this interval

$$
       (1+z)^{-2a}\le 1-2az+8a^2z^2,
$$

since half the absolute second derivative is at most $a(2a+1)(1-1/(128p))^{-2a-2}\le8a^2$. The conditional mean of $z$ is $1/D_s$, and

$$
 \mathbb E_{j-1}z^2
  \le \frac{8\|y\|^2/p+2B_0^2}{D_s^2}
  \le \frac{2}{ps}+\frac{2B_0^2}{s^2}.
$$

Here $\mathbb E_{j-1}\|\xi_j\|^4\le B_0^2$ and $D_s^2\ge4s\|y\|^2$. Consequently

$$
  \frac{\mathbb E_{j-1}F_s(y+\xi_j)}{F_s(y)}
  \le 1-\frac{2a}{D_s}+\frac as\left(\frac{16a}p+\frac{16aB_0^2}s\right)
  \le 1-\frac{2a}{D_s}+\frac{a}{2s}.
$$

On the other hand,

$$
  \log\frac{F_{s+1}(y)}{F_s(y)}
    =a\log(1+1/s)-2a\log(1+1/D_s)
    \ge \frac{a}{2s}-\frac{2a}{D_s}.
$$

Since $e^x\ge1+x$, this proves $\mathbb E_{j-1}F_s(Y_j-q)\le F_{s+1}(Y_{j-1}-q)$. Start with $s_0$ at the last step and increase $s$ by one for each preceding step. The resulting expectation is at most $(s_0+M)^{-a}$. On the target ball the function $F_{s_0}$ is at least $s_0^{-a}(1+R_0^2/s_0)^{-2a}$. Division proves the bound. $\blacksquare$

---

<a id="2_models/6_radial::def::segment"></a>`def::segment` << [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/3_walk::def::step_law](3_walk.md#2_models/3_walk::def::step_law), [2_models/3_walk::def::center](3_walk.md#2_models/3_walk::def::center), [2_models/4_smoothing::def::averages](4_smoothing.md#2_models/4_smoothing::def::averages), [2_models/4_smoothing::def::spectral_cut](4_smoothing.md#2_models/4_smoothing::def::spectral_cut)

**Definition (A random segment).**
In the stage admitting a successful selection retain the same $\mu,z$ for all $Q^{20}\le l\le Q^{30}$. For $y\sim\mu$ center the truncated displacement by setting

$$
       b'_y=b_y\mathbf1_{\{\|b_y\|\le10\sqrt F\}},\qquad
                         c_y=b'_y-\mathbb E_\mu b'_y .
$$

Take independent steps $y_j$ of law $\mu$ with $Y_0=1$ and $Y_j=y_1\cdots y_j$. Use the first $N=\lfloor l\rfloor$ steps and write

$$
 \begin{aligned}
 W&=\sum_{j=1}^N U_{Y_{j-1}}c_{y_j},\\
 W'&=(I-E_0)W\mathbf1_{\{\|W\|\le X\sqrt{l F}\}},\\
 W''&=W'-\mathbb E W',\qquad s^2=\mathbb E\|W''\|^2 .
 \end{aligned}
$$

---

<a id="2_models/6_radial::lem::moments"></a>`lem::moments` << [def::segment](#2_models/6_radial::def::segment), [2_models/3_walk::def::center](3_walk.md#2_models/3_walk::def::center), [2_models/4_smoothing::def::averages](4_smoothing.md#2_models/4_smoothing::def::averages), [2_models/1_window::def::projections](1_window.md#2_models/1_window::def::projections)

**Lemma (Moments before and after truncation).**
The segment satisfies

$$
 \mathbb E\|W''-W\|^2=o(lF),\qquad
 (1-o(1))lF\le s^2\le lF,\qquad
 \|\mathbb E W''(W'')^*\|\le 9lF/r .
$$

**Proof.**
By [tails](3_walk.md#2_models/3_walk::lem::tails) and [drift](3_walk.md#2_models/3_walk::lem::drift), truncation and centering give

$$
 \begin{gathered}
 \|c_y\|\le20\sqrt F,\qquad
 \mathbb E\|c_y\|^2=(1-o(1))F,\qquad
 \mathbb E c_yc_y^*\preceq C,\\
 \mathbb E\|(b_y-\mathbb E b_y)-c_y\|^2=o(F).
 \end{gathered}
$$

The summands of $W$ are martingale differences, so $\mathbb E\|W\|^2=(1-o(1))lF\le lF$. Furthermore,

$$
        \mathbb E WW^*\preceq\sum_{j=0}^{N-1}\Phi^j(C)\preceq3lV^{(0)}.
$$

Indeed $(1-1/l)^j\ge e^{-1}$ for $j\le l-1$ in the geometric expansion of [averages](4_smoothing.md#2_models/4_smoothing::def::averages).

For the fourth moment let $p$ be the sum before step $j$ and $q$ the next increment. In the expansion of $\|p+q\|^4$ the linear term has conditional mean zero. The remaining terms besides $\|p\|^4$ are bounded in absolute value by a constant times $\|p\|^2\|q\|^2+\|q\|^4$. As $\mathbb E\|p\|^2\le(j-1)F$ and $\|q\|\le20\sqrt F$, summing gives $\mathbb E\|W\|^4\ll l^2F^2$.

The tail above $X\sqrt{lF}$ costs $O(lF/X^2)$ in mean square. The projection costs at most $3l\operatorname{tr}(E_0V^{(0)})=o(lF)$ by [spectral_mass](5_transfer.md#2_models/5_transfer::lem::spectral_mass). Centering only decreases the error since $\mathbb E W=0$. This proves the first estimate and the bounds on $s^2$. Finally

$$
 \mathbb E W''(W'')^*\preceq 3l(I-E_0)V^{(0)}(I-E_0).
$$

Use the complementary bound in [spectral_mass](5_transfer.md#2_models/5_transfer::lem::spectral_mass). $\blacksquare$

---

<a id="2_models/6_radial::lem::separated"></a>`lem::separated` << [def::segment](#2_models/6_radial::def::segment), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet), [2_models/1_window::def::projections](1_window.md#2_models/1_window::def::projections), [2_models/3_walk::def::center](3_walk.md#2_models/3_walk::def::center)

**Lemma (Separated endpoints at one scale).**
Put $M=X^{10}$ and $R_l=\sqrt{M l F}$. For each $Q^{20}\le l\le Q^{30}$ there is a set $\mathcal D_l$ of at least $e^{r/2000}$ group elements satisfying

$$
 \begin{gathered}
   |g|_{\mathcal A}\le M l Q^{205},\qquad
   \|\beta_z(g)\|\le100R_l\qquad(g\in\mathcal D_l),\\
   \|\beta_z(g)-\beta_z(h)\|\ge10^{-3}R_l
                      \qquad(g,h\in\mathcal D_l,\ g\ne h).
 \end{gathered}
$$

**Proof.**
Take $M$ independent segments. Let $H_0=1$, let $H_j$ be the product of the first $j$ segment endpoints $Y_N$, and form

$$
              Z_l=\sum_{j=1}^M U_{H_{j-1}} W_j'' .
$$

After division by $s$, the summands are martingale differences with conditional second moment one. Their norms are at most $4X$ and their conditional second moment operators have norm at most $9lF/(rs^2)\le16/r$ by [moments](#2_models/6_radial::lem::moments). Apply [radial](#2_models/6_radial::lem::radial) with $p=r/16$, $B_0=4X$, $s_0=M/16$ and $R_0=0.01R_l/s$. The hypotheses hold since $10^5\le r\le X^2$ and $p^2 B_0^2=O(X^6)$. We have $R_0^2/s_0\le0.0032$, so for every fixed $q$,

$$
 \Pr(\|Z_l-q\|\le0.01R_l)
   \le\exp\big(-r(\log17-2\log(1.0032))/4096\big)\le e^{-r/1600}.
$$

Replacing $W''$ by $W$ costs $o(R_l)$ in root mean square. The rotated errors are martingale differences, and their second moments add by [moments](#2_models/6_radial::lem::moments). The same argument at the level of individual steps replaces $c_y$ by $b_y-\mathbb E b_y$ with total mean square error $M l\cdot o(F)$. Finally the drift contributes at most

$$
          M l Q^{-700}\sqrt F=o(R_l)
$$

by [drift](3_walk.md#2_models/3_walk::lem::drift). The cocycle identity in [alphabet](1_window.md#2_models/1_window::def::alphabet) identifies the resulting sum with $\beta_z(H_M)$.

Every conjugating law is dominated by $10e^{b+X^2}\nu$ by [domination](3_walk.md#2_models/3_walk::lem::domination). By the tail bound for the [geometric](2_selection.md#2_models/2_selection::def::geometric) walk and $b\le X^{700}$, with probability $1-o(1)$ every conjugator can be written with at most $nX^{705}$ letters. Indeed the union bound costs only $M l$ times $10\exp(b+X^2-X^{705}/2)$. Hence each step has length at most $2nX^{705}+Q^2\le Q^{205}$ by [witnesses](1_window.md#2_models/1_window::lem::witnesses).

Since $\mathbb E\|Z_l\|^2=Ms^2\le R_l^2$, Markov's inequality and the error estimates give probability at least $1/2$ for the joint event

$$
 \begin{gathered}
    |H_M|_{\mathcal A}\le M l Q^{205},\qquad
    \|\beta_z(H_M)\|\le100R_l,\qquad
    \|\beta_z(H_M)-Z_l\|\le10^{-3}R_l .
 \end{gathered}
$$

Take a maximal $10^{-3}R_l$-separated subset of these actual displacements and choose one group representative for each point. Every sample in the joint event has $Z_l$ within $0.01R_l$ of some selected point, by maximality and the triangle inequality. Thus there are at least $e^{r/1600}/2\ge e^{r/2000}$ representatives. $\blacksquare$

---

<a id="2_models/6_radial::lem::volume"></a>`lem::volume` << [2_models/2_selection::def::entry](2_selection.md#2_models/2_selection::def::entry), [2_models/2_selection::def::energies](2_selection.md#2_models/2_selection::def::energies), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::projections](1_window.md#2_models/1_window::def::projections), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet)

**Lemma (A drop at every stage).**
Under failure of separation, at any stage satisfying the [entry](2_selection.md#2_models/2_selection::def::entry) estimates one has

$$
                       F_{I_0}(b_q^-,2X^{-100})<Q^{-1000}B_q.
$$

**Proof.**
Otherwise [selection](2_selection.md#2_models/2_selection::lem::selection) gives a successful selection for this stage, with the pair of laws from [uniform_laws](2_selection.md#2_models/2_selection::lem::uniform_laws). Use [separated](#2_models/6_radial::lem::separated) at every $l=10^{16j}Q^{20}$ with integer $j\ge0$ and $l\le Q^{30}$. There are $\lfloor10u/(16\log10)\rfloor+1$ scales. The same center and energy work at all scales, so successive $R_l$ have ratio $10^8$.

Multiply one representative per scale in decreasing order of $l$. If two choices first differ at scale $l$, cancel the common prefix. The displacement vectors at this scale differ by at least $10^{-3}R_l$. Appending the two suffixes changes the comparison by at most

$$
          200R_l\sum_{j\ge1}10^{-8j}
                  =200R_l/(10^8-1)<10^{-3}R_l,
$$

using the cocycle identity. Thus the group products are distinct. Each product has alphabet length $O(uX^{10} Q^{235})<Q^{250}$, hence $S$-length at most $Q^{2152}$. Each scale contributes at least $r/2000$ to the logarithm of the count. This gives

$$
                h\ge\frac r{2000}\,\frac{10u}{16\log10}
                     >10^{-5} r u\ge2h,
$$

contrary to the choice of rank in [failure](1_window.md#2_models/1_window::as::failure). $\blacksquare$
