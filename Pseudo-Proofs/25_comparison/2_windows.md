---
namespace: 25_comparison/2_windows
imports:
  - 1_weight.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../6_diameter/1_record.md
  - ../6_diameter/3_socle.md
  - ../6_diameter/5_diameter.md
  - ../7_local/2_trace.md
  - ../7_local/4_balls.md
  - ../11_support/2_minimum.md
  - ../12_coordinates/2_sections.md
---

# Windows on the parent and on simple sections

We need three uses of the volume comparison. A long model tests a possible lift of an entire factor. A model on fixed powers has a better dimension bound. A third model, on smaller powers, can be constructed once the inverse displacement ratio has been estimated.

---

<a id="25_comparison/2_windows::def::action"></a>`def::action` << [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](1_weight.md#25_comparison/1_weight::def::weight), [12_coordinates/2_sections::def::selected](../12_coordinates/2_sections.md#12_coordinates/2_sections::def::selected), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Definition (Current action).**
For $n>e^{10w}$ take a stable $\Gamma\le P$ at threshold $\xi B$. Give it a symmetric generating set $Y$ containing $1$ with $Y\subseteq B_{X^F}$. Use the action $\alpha$ on all its selected factors, and set

$$
 \begin{gathered}
  A=\alpha(\Gamma),\qquad A_0=\prod_i T_i,\qquad
  \Sigma=\alpha(Y),\qquad f=\log|\Sigma|,\qquad
  C_s=A_0\cap\Sigma^{\lfloor s\rfloor},\\
  L_i=\alpha_i(\Gamma),\qquad
  \Omega_i=\alpha_i(Y),\qquad
  J_i=T_i\cap\Omega_i^{2[L_i:T_i]+1}.
 \end{gathered}
$$

Call $i$ slow if $\Delta(L_i,\Omega_i)\ge D_*$. Write $\pi$ for projection to the slow coordinates, including their outer actions. This choice is made anew on changing either $\Gamma$ or $Y$. We say the letters are inner if $\Sigma\subseteq A_0$, in which case $A=A_0$.

---

<a id="25_comparison/2_windows::lem::slow"></a>`lem::slow` << [def::action](#25_comparison/2_windows::def::action), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Lemma (Rewriting inner words).**
For every selected $i$ the set $J_i$ generates $T_i$, and

$$
 T_i\cap\Omega_i^{\lfloor s\rfloor}\subseteq J_i^{\lfloor s\rfloor}
 \quad(s\ge0),\qquad
 H_{J_i}(r)\le H(X^{F+2}r)\quad(r\ge1).
$$

A slow coordinate satisfies $D_{J_i}\ge D_* X^{-4}$.

**Proof.**
Choose representatives of length at most $[L_i:T_i]-1$ for the quotient, including the identity. Inserting them at the prefixes as in [schreier](../6_diameter/3_socle.md#6_diameter/3_socle::lem::schreier) proves the inclusion and generation. By [Kohl](../references.md#references::ref::Kohl) the index is $O(X)$, so each $J_i$-letter lifts into $B_{X^{F+2}}$. In addition

$$
  \Delta(L_i,\Omega_i)\le [L_i:T_i]+(2[L_i:T_i]+1)\Delta(T_i,J_i).
$$

Use [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) and the lower bound on $D_*$ from [size](1_weight.md#25_comparison/1_weight::lem::size). $\blacksquare$

---

<a id="25_comparison/2_windows::def::separated"></a>`def::separated` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [25_comparison/1_weight::def::scales](1_weight.md#25_comparison/1_weight::def::scales)

**Definition (Separation at the original parameter).**
A separated model has dimension at most $X^3$, error at most $X^{-1000}$, distance at least $10^{-5}$ from the identity in operator norm at nonidentity elements, and absolute trace gap $\gamma=10^{-36}/4$ there. The gap means that the absolute normalized trace is at most $1-\gamma$.

---

<a id="25_comparison/2_windows::lem::windows"></a>`lem::windows` << [def::action](#25_comparison/2_windows::def::action), [def::separated](#25_comparison/2_windows::def::separated), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](1_weight.md#25_comparison/1_weight::def::weight), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Lemma (Long and fixed powers).**
Take $(T,J)=(P,S)$, or take $(T,J)=(T_i,J_i)$ at any slow coordinate. For the former use either its word balls or $V_s$, for the latter its word balls.

1. At every fixed radius $X^a$, $a\ge1$, there is a separated model of error $\le X^{-b}$ for any prescribed fixed $b\ge1000$, with

   $$
       \log(2d)\le k+O_{a,b,t}(L).
   $$

2. There is a separated model up to radius $D X^{-C_L}$ on $P$ and up to radius $D X^{-R_0-4-C_L}$ on a slow factor. In particular, every $1\ne x\in B_{DX^{-7R}}$ satisfies $p(x)\ge n K^{-1.01}$.

3. If $k\le K^{.5+100t}$ the fixed power assertion also holds for $T_i,J_i$ at any selected coordinate.

**Proof.**

1. **Fixed powers.** The groups have the required classical dimension by [large](../6_diameter/1_record.md#6_diameter/1_record::def::large) and [size](1_weight.md#25_comparison/1_weight::lem::size). Use [slow](#25_comparison/2_windows::lem::slow) and part 3 of [comparison](1_weight.md#25_comparison/1_weight::lem::comparison) at the larger fixed radius specified in [large_window](../7_local/4_balls.md#7_local/4_balls::lem::large_window). Indeed $D_J$ dominates every fixed power by [size](1_weight.md#25_comparison/1_weight::lem::size). The model dimension is at most a constant times one plus the log size of the enlarged ball divided by $K$.

2. **Long interval.** Use the same model lemma with accuracy $1000$ and the lower bound on $D_J$. For projective support use [long_support](../11_support/2_minimum.md#11_support/2_minimum::cor::long_support) on the parent word balls with $v=DX^{-7R}$, since $D X^{-C_L}\ge vX^{4000}$.

3. **Additional coordinates.** For each fixed $a'$ we have $\log H_{J_i}(X^{a'})\le k+(F+2+a')L$ by [slow](#25_comparison/2_windows::lem::slow) and [comparison](1_weight.md#25_comparison/1_weight::lem::comparison). This is $o(\log B-w)$ by [size](1_weight.md#25_comparison/1_weight::lem::size). Hence the corresponding word ball is proper and $\Delta(T_i,J_i)>X^{a'}$. We may take $a'$ arbitrarily large and apply [large_model](../7_local/4_balls.md#7_local/4_balls::cor::large_model) with the same volume estimate. $\blacksquare$

---

<a id="25_comparison/2_windows::def::small"></a>`def::small` << [25_comparison/1_weight::def::scales](1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal)

**Definition (Small initial volumes).**
For $k\le K^{\alpha_0}$ put

$$
 \begin{gathered}
 \alpha_0=.5+100t,\quad\theta=.5+150t,\quad\beta=.5+200t,
 \quad\chi=.5+250t,\quad\mu=.5+350t,\quad \nu=1+400t,\\
 \widehat k=K^\theta,\qquad \mathsf B=K^\beta,\qquad
 L_0=\lceil e^{K^\chi}\rceil,\qquad X_0=\lceil e^{K^\mu}\rceil .
 \end{gathered}
$$

In particular $2\theta<\nu<2\mu$, $X_0^a<M$ for every fixed $a$ eventually and $M L_0^6<\mathcal M$.

---

<a id="25_comparison/2_windows::lem::local"></a>`lem::local` << [def::small](#25_comparison/2_windows::def::small), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](1_weight.md#25_comparison/1_weight::def::weight), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Lemma (Models at a reduced parameter).**
Let $(T,J)$ be as in [comparison](1_weight.md#25_comparison/1_weight::lem::comparison), with $D_J\ge D X^{-r}$ for fixed $r$. Suppose $P_s$ is an integer at most $X$ and

$$
   k+L=o(\log P_s),\qquad K(1+k/L)=o((\log P_s)^2).
$$

For any fixed $a\ge1$, $b\ge1000$ there is a fixed $c>a$ such that on $J^{\lfloor P_s^a\rfloor}$ there is a unitary model with error at most $P_s^{-b}$, distance at least $5\cdot10^{-5}$ from every unit scalar on nonidentity elements and dimension

$$
                 d\ll 1+H_J(P_s^c)/\log P_s .
$$

In particular this holds at $P_s=X_0$ in the small range.

**Proof.**
We have $P_s^c\le D_J$ for every fixed $c$ by [size](1_weight.md#25_comparison/1_weight::lem::size), and $\log D_J\ll K^2=o(P_s)$ by [diameter](../6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) at $\lceil\log|T|\rceil\le X$ and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison). Parts 3 and 4 of [comparison](1_weight.md#25_comparison/1_weight::lem::comparison) give

$$
  H_J(P_s^c)\le \exp(k+(r+c)L)=P_s^{o(1)},\qquad
  \log(D_T^+/D_J)\le K(r+k/L)=o((\log P_s)^2).
$$

Use [word_model](../7_local/4_balls.md#7_local/4_balls::thm::word_model) with ratio constant one. The theorem uses only this local volume bound at the prescribed fixed power. For $X_0$, note $\alpha_0<\mu$ and

$$
     K(1+k/L)\ll K^{1+598t}=o(K^{2\mu}).
$$

This proves both assertions. $\blacksquare$

---

<a id="25_comparison/2_windows::cor::initial"></a>`cor::initial` << [def::small](#25_comparison/2_windows::def::small), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Corollary (Packing the initial letters).**
In the small range we have $H(X_0^c)=(1+o(1))h$ for each fixed $c\ge1$, and $h\gg K^{2\mu}$. In all ranges $k\ge\lambda$ eventually.

**Proof.**
The first estimate follows from [comparison](1_weight.md#25_comparison/1_weight::lem::comparison) since $\mu+\delta+2t=1-148t$. The word ball at $X_0$ contains a geodesic of length $X_0$ by [size](1_weight.md#25_comparison/1_weight::lem::size) and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison), so $h\to\infty$. Take the model in [local](#25_comparison/2_windows::lem::local) on $P$ with $J=S$, $a=1$. For different letters $x,y$ the matrices are a fixed distance apart in operator norm, using the error at $x^{-1}y$ and separation there. Balls of a fixed sufficiently small radius about the matrices are disjoint in the real normed space of dimension $2d^2$ and lie in a ball of fixed radius. Comparison of volumes yields

$$
         \sqrt h\ll d\ll 1+h/K^\mu.
$$

This gives the lower bound and $k\ge\lambda$ since $2\mu>1$. Outside the small range the last assertion is immediate. $\blacksquare$
