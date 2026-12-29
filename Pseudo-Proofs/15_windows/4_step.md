---
namespace: 15_windows/4_step
imports:
  - ../1_foundations/1_notation.md
  - ../8_moments/1_tests.md
  - ../8_moments/3_detection.md
  - ../12_states/1_state.md
  - ../13_charges/6_decreases.md
  - ../14_orders/2_pair.md
  - 1_scales.md
  - 3_narrow.md
---

# Choosing one centralizer for the transition and the order estimate

We work inside one interval of radii with a small volume increment and limited change in the largest centralizer intersection. We use two different enlargements of the interval's lower scale. The first controls an order probability, the second supplies the powers used across transitions.

---

<a id="15_windows/4_step::def::grid"></a>`def::grid` << [15_windows/3_narrow::def::effective](3_narrow.md#15_windows/3_narrow::def::effective), [15_windows/1_scales::as::low](1_scales.md#15_windows/1_scales::as::low)

**Definition (Intersections in a word ball).**
In the presence of the extra trace condition, use $V_s=A^{\lfloor s\rfloor}$ as above and set, for $s\ge1$,

$$
  \Gamma_A(s)=\max_{1\ne x\in V_s}h(C_Q(x)\cap V_s),\qquad
  \Gamma_*(s)=\max\{\Gamma_A(s),b/w^2\},\qquad q_0=\lceil w^{600}\rceil.
$$

Take any interval $[a,q_0a]\subseteq[1,Z_0]$ with integral $a\ge1$ satisfying

$$
        h(V_{q_0a})-h(V_a)\le b/\sqrt w,\qquad
        \Gamma_*(q_0a)\le2\Gamma_*(a).
$$

Write $s=a\lceil w^{10}\rceil$ and $g=\Gamma_A(s)$.

---

<a id="15_windows/4_step::lem::interval"></a>`lem::interval` << [def::grid](#15_windows/4_step::def::grid), [15_windows/3_narrow::def::narrow](3_narrow.md#15_windows/3_narrow::def::narrow), [15_windows/1_scales::as::low](1_scales.md#15_windows/1_scales::as::low)

**Lemma (Existence of an interval).**
At least one such interval exists.

**Proof.**
There are $\lfloor\log Z_0/\log q_0\rfloor\gg j^{3/4}\ell/\log w$ consecutive full intervals on the geometric progression starting at $1$. The total increase in log size is at most $b$, since $Z_0<R$ by [narrow_bounds](3_narrow.md#15_windows/3_narrow::lem::narrow_bounds) and $h(V_R)\le2b$. Thus at most $\sqrt w$ intervals violate the first inequality. Since $\Gamma_*$ increases from at least $b/w^2$ to at most $2b$, at most $\log_2(2w^2)$ violate the second. By $w\ll\sqrt j\,\ell$ the number of intervals divided by $\sqrt w+\log w$ tends to infinity. $\blacksquare$

---

<a id="15_windows/4_step::lem::application"></a>`lem::application` << [def::grid](#15_windows/4_step::def::grid), [15_windows/3_narrow::def::effective](3_narrow.md#15_windows/3_narrow::def::effective)

**Lemma (The moment test inside the interval).**
Suppose on a subsequence that $w'\to\infty$, $w'=O(w)$, $a\le t$ and

$$
          t(w')^6\le q_0a,\qquad w'\Gamma_A(t(w')^6)=o(b).
$$

Then $w'\ne\log(2p_1)$ eventually. There is a state $\sigma$ supported on $\Pi$ with

$$
      p_1\|\sigma\|\ll1,\qquad
      |\operatorname{tr}(\sigma\tau(x))|\le2e^{-w'}
                      \qquad(1\ne x\in V_{2t}).
$$

**Proof.**
Use [screen](../8_moments/1_tests.md#8_moments/1_tests::as::screen) and [fibers](../8_moments/1_tests.md#8_moments/1_tests::as::fibers) for the balls $V_{tz}$ indexed by $z$, with width $w'$ and the default moment and radius, and use $a_0=p_1$ in [density](../8_moments/1_tests.md#8_moments/1_tests::def::density). The domain is $\Omega=V_{D_0'}$ of [effective](3_narrow.md#15_windows/3_narrow::def::effective), containing $V_{q_0a}$. Here $H=h(V_t)\ge b$, $(w')^2=o(b)$ and the log size increment to $V_{t(w')^6}$ is at most $b/\sqrt w=o(H)$. The hypothesized centralizer bound applies to the entire test ball. By [narrow_bounds](3_narrow.md#15_windows/3_narrow::lem::narrow_bounds), $w'=o(\log Z_0)$, so the operator error is at most $10 Z^{-2000}\le e^{-100w'}$.

The initial state $I/p_1$ has density one and has the required coefficient gap by [effective](3_narrow.md#15_windows/3_narrow::def::effective). Both conclusions now follow from [detection](../8_moments/3_detection.md#8_moments/3_detection::thm::detection), restricting to a further subsequence of equalities if the first failed. $\blacksquare$

---

<a id="15_windows/4_step::lem::intersection"></a>`lem::intersection` << [def::grid](#15_windows/4_step::def::grid), [15_windows/3_narrow::def::effective](3_narrow.md#15_windows/3_narrow::def::effective)

**Lemma (Size of the chosen centralizer).**
For every interval as in [grid](#15_windows/4_step::def::grid),

$$
              g\gg b/w,\qquad \Gamma_A(q_0a)\le2g,\qquad
              0\le\beta=\log(2b/g)\le\log w+O(1).
$$

**Proof.**
Put $w_1=\log(2p_1)$. Apply [matrix_packing](../1_foundations/1_notation.md#1_foundations/1_notation::lem::matrix_packing) to $A$ and $\tau$ with $\alpha=5\cdot10^{-5}$ using [effective](3_narrow.md#15_windows/3_narrow::def::effective). This gives $b=O(p_1^2)$. Hence $w_1\to\infty$ and $w_1=O(w)$ by $p_1\le3d$ and [narrow_bounds](3_narrow.md#15_windows/3_narrow::lem::narrow_bounds).

If $g=o(b/w)$ on a subsequence then $a w_1^6\le s$ and $w_1\Gamma_A(a w_1^6)=o(b)$. This contradicts [application](#15_windows/4_step::lem::application) with $t=a$ and $w'=w_1$. Failure of the uniform lower bound would give just such a subsequence. Thus $\Gamma_*(a)\le g$ for large indices, and the interval condition gives the second bound. The last bounds follow from $g\le h(A^R)\le2b$ and the lower bound. $\blacksquare$

---

<a id="15_windows/4_step::lem::order"></a>`lem::order` << [def::grid](#15_windows/4_step::def::grid), [15_windows/3_narrow::def::effective](3_narrow.md#15_windows/3_narrow::def::effective), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Lemma (An order estimate for the same element).**
Choose any $1\ne y\in V_s$ attaining $g=h(C_Q(y)\cap V_s)$. With $\beta$ as in [intersection](#15_windows/4_step::lem::intersection), along every subsequence where $\beta\to\infty$ we have, eventually,

$$
                 \operatorname{ord}(y)>k=\lfloor e^{\beta/10}\rfloor.
$$

**Proof.**
Write $w'=1000\beta$ and use $B_z=V_{4sz}$. Since $k\ll w^{1/10}$ and $\beta\le\log w+O(1)$ by [intersection](#15_windows/4_step::lem::intersection),

$$
             4s k^{300}(w')^6< q_0a,\qquad
             w'\Gamma_A(q_0a)/b\ll\beta e^{-\beta}=o(1).
$$

Thus [application](#15_windows/4_step::lem::application) with $t=4s k^{300}$ gives a state $\sigma$ supported on $\Pi$ of bounded density $p_1\|\sigma\|\ll1$. Its coefficients on nonidentity elements of $B_{k^{300}}$ have absolute values at most $2e^{-w'}$ in the local model.

Use the true representation $\widehat U$ from [effective](3_narrow.md#15_windows/3_narrow::def::effective). The state has trace one and is supported on the compression space. For $z\in B_{k^{300}}$,

$$
 \begin{aligned}
   \|(I-\Pi)\widehat U_z\sqrt{\sigma}\|_2
        &\le 2q_R^{-6}+Z^{-1960}\ll k^{-1000},\\
   |\operatorname{tr}(\sigma\widehat U_z)|
        &\le 2e^{-w'}+q_R^{-12}+Z^{-3920}\ll k^{-40}
                                  \qquad(z\ne1).
 \end{aligned}
$$

Indeed the first bound uses $\|\sqrt\sigma\|_2=1$ and the commutator norm. The second uses the operator error in the compression. The powers of $q_R,Z$ suffice since $\log k=O(\log w)$ and $w=o(\log Z_0)$ by [narrow_bounds](3_narrow.md#15_windows/3_narrow::lem::narrow_bounds).

Set $F=h(B_1)$. Then $b\le F\le2b$, $k^{12}=o(b)$, $p_1\log k=o(b)$ by [narrow_bounds](3_narrow.md#15_windows/3_narrow::lem::narrow_bounds), and $h(B_{k^{300}})-F\le b/\sqrt w$. All centralizer intersections on $B_{k^{300}}$ for its nonidentity elements have log size at most $2g=o(F)$. Apply [pair](../14_orders/2_pair.md#14_orders/2_pair::prop::pair) with $K=k$, $E=\Pi$ and density parameter zero. For independent uniform $x_1,x_2\in B_1$ we obtain


$$
             \Pr(\operatorname{ord}(x_1^{-1}x_2)=t_0)
                          \le e^{-cF/t_0}\qquad(2\le t_0\le k)
$$

with an absolute $c>0$.

For a lower bound use $y^{V_s}\subseteq V_{3s}$. Each conjugate has at most $\exp(\Gamma_A(2s))$ preimages in $V_s$, since left differences of two preimages centralize $y$. Every $x_1\in V_s$ and every conjugate $y'$ give a distinct ordered pair $(x_1,x_1y')$ in $B_1^2$. Therefore

$$
 \begin{aligned}
  \Pr(x_1^{-1}x_2\in y^{V_s})
    &\ge \exp\left(-\Gamma_A(2s)-2(h(V_{4s})-h(V_s))\right)\\
    &\ge \exp\left(-2g-2b/\sqrt w\right)=\exp(-o(F/k)).
 \end{aligned}
$$

In the last estimate $kg/b\le2e^{-.9\beta}$ and $k/\sqrt w=o(1)$. Every conjugate has the same order, so an order at most $k$ contradicts the upper bound. $\blacksquare$

---

<a id="15_windows/4_step::prop::low_step"></a>`prop::low_step` << [15_windows/1_scales::as::windows](1_scales.md#15_windows/1_scales::as::windows), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready)

**Proposition (Transition from the two word balls).**
Under the two word ball assumptions there is a transition by one full inverse image with

$$
                        r'=rR,\qquad \delta'\le\delta
$$

and a loss parameter as in [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost).

**Proof.**
If the second case of [trace_or_step](3_narrow.md#15_windows/3_narrow::prop::trace_or_step) applies, use its transition with $\beta=0$. Otherwise use the data in its first case. Take an interval by [interval](#15_windows/4_step::lem::interval) and choose $y$ as in [order](#15_windows/4_step::lem::order). Form the table

$$
                         T=C_Q(y)\cap V_s .
$$

Since $s\le Z_0<R$, $T$ and $y$ lie in $D_R$. They have original lengths at most $2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). By the stronger bound of [loss](3_narrow.md#15_windows/3_narrow::lem::loss) with $c=2$ and by [intersection](#15_windows/4_step::lem::intersection), the image of $T$ has log size at least $g-o(b/w)\ge g/2$. Use [centralizer](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer) with $t=R$. We get $b'\ge g/2$ and $\log^+(b/b')\le\beta$.

Along a subsequence with $\beta\to\infty$, use $k$ from [order](#15_windows/4_step::lem::order). Then $\log k\sim\beta/10$ and $k\ll w^{1/10}=P^{o(1)}$. To obtain the family apply [rescale](../13_charges/6_decreases.md#13_charges/6_decreases::lem::rescale) to the original word balls $V_z$, with lower radius $s$ and upper radius $q_0a$. Indeed

$$
 10ks(10\log k)^6<q_0a,\qquad
 (10\log k)^2+(10\log k)\Gamma_A(q_0a)=o(b)
$$

by [intersection](#15_windows/4_step::lem::intersection) and $g/b=2e^{-\beta}$. The volume increment is at most $b/\sqrt w$ by [grid](#15_windows/4_step::def::grid), and $V_{q_0a}\subseteq D_R$ has the original length bound by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). This gives all the conditions in [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost) for the chosen $T$. $\blacksquare$
