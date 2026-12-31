---
namespace: 15_windows/4_step
imports:
  - ../1_foundations/1_notation.md
  - ../8_moments/1_tests.md
  - ../8_moments/3_detection.md
  - ../10_scales/1_parameters.md
  - ../12_states/1_state.md
  - ../13_charges/6_decreases.md
  - ../14_orders/2_pair.md
  - ../14_orders/3_single.md
  - 1_scales.md
  - 3_narrow.md
---

# Choosing one centralizer for the transition and the order estimate

We first apply the moment test at the unit word ball. This forces a lower bound on the largest centralizer intersection at a specified radius. We can then select the table and test the order of its defining element on the same interval.

---

<a id="15_windows/4_step::lem::application"></a>`lem::application` << [15_windows/1_scales::as::low](1_scales.md#15_windows/1_scales::as::low), [15_windows/1_scales::as::windows](1_scales.md#15_windows/1_scales::as::windows), [15_windows/3_narrow::def::narrow](3_narrow.md#15_windows/3_narrow::def::narrow), [15_windows/3_narrow::def::effective](3_narrow.md#15_windows/3_narrow::def::effective)

**Lemma (A moment test at a word radius).**
Assume the two word ball conditions and the extra trace condition. For $s\ge1$ use the word balls $V_s=A^{\lfloor s\rfloor}$ and write $\Gamma_V(s)=\max_{1\ne x\in V_s} h(C_Q(x)\cap V_s)$. On a subsequence suppose $w'\to\infty$, $w'=O(w)$, $t\ge1$ and

$$
    t(w')^6\le Z_0,\qquad
    h(V_{t(w')^6})-h(V_t)+w'\Gamma_V(t(w')^6)=o(b).
$$

Then $w'\ne\log(2p_1)$ eventually. There is a state $\sigma$ supported on $\Pi$ with

$$
      p_1\|\sigma\|\ll1,\qquad
      |\operatorname{tr}(\sigma\tau(x))|\le2e^{-w'}
                      \qquad(1\ne x\in V_{2t}).
$$

**Proof.**
Use [screen](../8_moments/1_tests.md#8_moments/1_tests::as::screen) and [fibers](../8_moments/1_tests.md#8_moments/1_tests::as::fibers) for the balls $V_{tz}$ indexed by $z$, with width $w'$ and the default moment and radius. Set $a_0=p_1$ in [density](../8_moments/1_tests.md#8_moments/1_tests::def::density). The domain $\Omega=V_{D_0'}$ of [effective](3_narrow.md#15_windows/3_narrow::def::effective) contains $V_{Z_0}$. Here $H=h(V_t)\ge b$, $(w')^2=o(b)$ since $w=\log(2b/\log 2)$, and the hypotheses give both the increment and the full centralizer bound. By [narrow_bounds](3_narrow.md#15_windows/3_narrow::lem::narrow_bounds), $w'=o(\log Z_0)$, so the operator error is at most $10 Z^{-2000}\le e^{-100w'}$.

The initial state $I/p_1$ has density one and the required coefficient gap. Apply both parts of [detection](../8_moments/3_detection.md#8_moments/3_detection::thm::detection), restricting to a subsequence of equalities if $w'=\log(2p_1)$ occurs infinitely often. $\blacksquare$

---

<a id="15_windows/4_step::lem::intersection"></a>`lem::intersection` << [15_windows/1_scales::as::low](1_scales.md#15_windows/1_scales::as::low), [15_windows/1_scales::as::windows](1_scales.md#15_windows/1_scales::as::windows), [15_windows/3_narrow::def::narrow](3_narrow.md#15_windows/3_narrow::def::narrow), [15_windows/3_narrow::def::effective](3_narrow.md#15_windows/3_narrow::def::effective)

**Lemma (Starting the interval at a known radius).**
Under the same two word ball and trace conditions, $\Gamma_V(w^{10})\gg b/w$. In particular [centralizer_interval](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval) applies to the word balls with

$$
       h_0=b,\qquad z=w,\qquad a=w^{10},\qquad
       N=\lceil2\sqrt w\rceil,\qquad u_N\le Z_0 .
$$

**Proof.**
Put $w_1=\log(2p_1)$. Apply [matrix_packing](../1_foundations/1_notation.md#1_foundations/1_notation::lem::matrix_packing) to $A$ and $\tau$ with $\alpha=5\cdot10^{-5}$ using [effective](3_narrow.md#15_windows/3_narrow::def::effective). This gives $b=O(p_1^2)$. Hence $w_1\to\infty$ and $w_1=O(w)$ by $p_1\le3d$ and [narrow_bounds](3_narrow.md#15_windows/3_narrow::lem::narrow_bounds).

We have $w_1^6\le w^{10}\le W^{300}$ eventually, since $w=O(\sqrt j\,\ell)$. Thus [low](1_scales.md#15_windows/1_scales::as::low) gives

$$
     h(V_{w_1^6})-h(V_1)\le b/j=o(b).
$$

Also $\log u_N=(10+100N)\log w=O(\sqrt w\log w)=o(\log Z_0)$. If the claimed lower bound failed, we could take a subsequence with $\Gamma_V(w^{10})=o(b/w)$. Then $w_1\Gamma_V(w_1^6)=o(b)$, contradicting [application](#15_windows/4_step::lem::application) with $t=1$ and $w'=w_1$.

Finally $w^2=o(b)$ and $\log w=o(\log P)$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). The log sizes on the grid lie between $b$ and $2b$ since $u_N\le Z_0<R$. This verifies the interval hypotheses. $\blacksquare$

---

<a id="15_windows/4_step::lem::order"></a>`lem::order` << [15_windows/1_scales::as::low](1_scales.md#15_windows/1_scales::as::low), [15_windows/1_scales::as::windows](1_scales.md#15_windows/1_scales::as::windows), [15_windows/3_narrow::def::narrow](3_narrow.md#15_windows/3_narrow::def::narrow), [15_windows/3_narrow::def::effective](3_narrow.md#15_windows/3_narrow::def::effective), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Lemma (Order at the selected radius).**
In [intersection](#15_windows/4_step::lem::intersection) take any interval $[s,s_+]$ supplied by [centralizer_interval](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval). Let $1\ne y\in V_s$ attain $g=\Gamma_V(s)$ and put $\beta=\log(2b/g)$. Along every subsequence where $\beta\to\infty$ we eventually have

$$
                \operatorname{ord}(y)>k=\lfloor e^{\beta/10^5}\rfloor .
$$

**Proof.**
Put $B_z=V_{4sz}$ and $w_0=2000\log k$. By part 2 of [centralizer_interval](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval),

$$
    4sk^{300}w_0^6\le s_+\le Z_0,\qquad
    h(V_{s_+})-h(V_s)+\Gamma_V(s_+)=o(b/k).
$$

Thus [application](#15_windows/4_step::lem::application) applies at $t=4sk^{300}$ with $w'=w_0$, since $w_0=O(\log w)$ and $w_0=o(k)$. Its state $\sigma$ has $p_1\|\sigma\|\ll1$. In the true representation of [effective](3_narrow.md#15_windows/3_narrow::def::effective), for $x\in B_{k^{300}}$ we have

$$
 \begin{aligned}
   \|(I-\Pi)\widehat U_x\sqrt\sigma\|_2
        &\le 2q_R^{-6}+Z^{-1960}\ll k^{-1000},\\
   |\operatorname{tr}(\sigma\widehat U_x)|
        &\le 2k^{-2000}+q_R^{-12}+Z^{-3920}\ll k^{-60}
                                  \qquad(x\ne1).
 \end{aligned}
$$

The first bound uses $\|\sqrt\sigma\|_2=1$ and the commutator norm. The second uses the operator error in the compression. The powers suffice since $\log k=O(\log w)=o(\log Z_0)$ and $\log q_R\asymp\log R$ by [models](1_scales.md#15_windows/1_scales::lem::models).

Take $K=k$ and $E=\Pi$ in [extraction](../14_orders/2_pair.md#14_orders/2_pair::lem::extraction). The resulting projection has rank $r\le p_1$ and the required domination, commutators and coefficients on $B_{k^2}$. By [narrow_bounds](3_narrow.md#15_windows/3_narrow::lem::narrow_bounds), $p_1\log k=o(b)$. With $F=h(B_1)\ge b$ we have $k^{12}=o(F)$, $h(B_2)=F+o(F)$ and the centralizer log sizes on $B_{k^2}$ are at most $\Gamma_V(s_+)=o(F)$. Thus [pair](../14_orders/2_pair.md#14_orders/2_pair::prop::pair) applies. Since

$$
      2(F-h(V_s))+h(C_Q(y)\cap V_{2s})=o(F/k),
$$

[single](../14_orders/3_single.md#14_orders/3_single::prop::single) gives the result. $\blacksquare$

---

<a id="15_windows/4_step::prop::low_step"></a>`prop::low_step` << [15_windows/1_scales::as::windows](1_scales.md#15_windows/1_scales::as::windows), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready)

**Proposition (Transition from the two word balls).**
Under the two word ball assumptions there is a transition by one full inverse image with

$$
                        r'=rR,\qquad \delta'\le\delta
$$

and a loss parameter as in [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost).

**Proof.**
If the second case of [trace_or_step](3_narrow.md#15_windows/3_narrow::prop::trace_or_step) applies, use its transition with $\beta=0$. Otherwise take an interval $[s,s_+]$ and an element $y$ as in [intersection](#15_windows/4_step::lem::intersection) and [order](#15_windows/4_step::lem::order). Form $T=C_Q(y)\cap V_s$ and fix $\beta=\log(2b/h(T))$. By part 1 of [centralizer_interval](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval), $h(T)\gg b/w$. The stronger bound of [loss](3_narrow.md#15_windows/3_narrow::lem::loss) with $c=2$ applies since $s\le Z_0$, and gives

$$
          h(\rho_{\langle T\rangle}(T))\ge h(T)-o(b/w)\ge h(T)/2.
$$

We have $V_{s_+}\subseteq D_R$, so all its elements have original length at most $2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Use [centralizer](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer) with $t=R$ to get the transition and $\log^+(b/b')\le\beta$. Along any subsequence with $\beta\to\infty$, [order](#15_windows/4_step::lem::order) provides the required order for this same $y$. Part 3 of [centralizer_interval](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval) now gives the family for $T$. $\blacksquare$
