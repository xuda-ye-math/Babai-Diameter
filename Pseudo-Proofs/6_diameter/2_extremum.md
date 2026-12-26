---
namespace: 6_diameter/2_extremum
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../2_models/1_window.md
  - ../2_models/7_compression.md
  - 1_record.md
---

# The extremal group and its two models

---

<a id="6_diameter/2_extremum::def::budget"></a>`def::budget` << [6_diameter/1_record::as::record](1_record.md#6_diameter/1_record::as::record), [6_diameter/1_record::def::large](1_record.md#6_diameter/1_record::def::large)

**Definition (Budget).**
For every large $T$ with $B_T=\log|T|\le X$ and every symmetric generating set $A$ containing $1$, put

$$
 F(T,A)=10^{18} u(1+\log B_T)
              +\frac{10^5 u}{\log\log X}\log\frac{B_T}{\log|A|}.
$$

Uniformly, $10^{18}u\le F(T,A)\ll u\log X$. We use the same coefficients at every group order.

---

<a id="6_diameter/2_extremum::lem::choice"></a>`lem::choice` << [def::budget](#6_diameter/2_extremum::def::budget), [1_foundations/2_displacement::def::inverse_gap](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::inverse_gap), [1_foundations/2_displacement::def::extremum](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::extremum)

**Lemma (Extremal group).**
At every sufficiently large record there is a large group $P$ with $\log|P|\le X$ and $D_0(A)>e^{F(P,A)}$ for some $A$. Choose $P$ of least order. Take its extremal generating set $S$ and displacement balls $V_s$ with this budget. With

$$
      B=\log|P|,\qquad h=\log|S|,\qquad D=\lfloor e^{F(P,S)}\rfloor
$$

we have

$$
                    S=V_1,\qquad \log|V_s|\le h s^{\log\log X/(10^5u)}
                      \quad(s\ge1).
$$

If $T$ is large and $A$ as above satisfies

$$
   B_T\le(1-\delta/4)B,\qquad
                 \frac{\log|A|}{B_T}\ge\frac{h}{(\log X)^6 B},
$$

then $\Delta(T,A)\le D Q^{-2000}$. Here $\delta$ is the [support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support) threshold.

**Proof.**
A maximizer $T$ in the record definition has log diameter $M_X (\log X)^2$, with $u\log X=o(M_X (\log X)^2)$. It is large by [small](1_record.md#6_diameter/1_record::lem::small). The [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) of diameter and inverse displacement gives $\log D_0(A)\ge M_X(\log X)^2-\log(200X)>F(T,A)$ for a symmetric set realizing the maximum. Take $P,S$ as stated. The ball bound is [growth](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::growth).

For the last assertion $T$ has strictly smaller order. The density condition bounds the increase of the last logarithm in $F$ by $6\log\log X$. Comparison and minimality give

$$
 \begin{aligned}
 \log\Delta(T,A)&\le F(T,A)+O(\log X)\\
 &\le F(P,S)-10^{18}u\log(1/(1-\delta/4))+6\cdot10^5u+O(\log X).
 \end{aligned}
$$

Since $10^{18}\log(1/(1-\delta/4))\ge10^{18}\delta/4>10^7$ and $\log X=o(u)$, the saving exceeds $2001u$, which absorbs the rounding of $D$. $\blacksquare$

---

<a id="6_diameter/2_extremum::as::extremal"></a>`as::extremal` << [def::budget](#6_diameter/2_extremum::def::budget), [1_foundations/2_displacement::def::extremum](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::extremum), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)

**Assumption (Extremal data).**
Throughout the remaining argument take $P,S,B,h,D,V_s$ as in [choice](#6_diameter/2_extremum::lem::choice). The record group may have larger order than $P$.

---

<a id="6_diameter/2_extremum::lem::models"></a>`lem::models` << [as::extremal](#6_diameter/2_extremum::as::extremal), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [2_models/1_window::as::window](../2_models/1_window.md#2_models/1_window::as::window)

**Lemma (Two model radii).**
There are local unitary models on $V_{Q^{40}}$ and on $V_{D Q^{-1000}}$, each of dimension at most $X^3$ and error at most $Q^{-9}$. Every nonidentity element of the corresponding domain has image at operator norm distance at least $5\cdot10^{-5}$ from every unit scalar. Write $\pi,d$ for the first model and its dimension. Then

$$
           d\ll h(\log X)^{1/100}/u,\qquad h\gg u^2 (\log X)^{-1/50},
                 \qquad (\log X)\log\log X=o(h).
$$

**Proof.**
In both applications of [local_model](../2_models/7_compression.md#2_models/7_compression::thm::local_model), the radius is at most $D Q^{-1000}$. The budget bound gives $\log D_+=O(u\log X)$ and the extremal vector has norm $D_0(S)\in[D,e^X]$ by [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison). The remaining window condition follows from [movement](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::movement). The dimension in either case is $O(10^5+X/u)$. For the first, [choice](#6_diameter/2_extremum::lem::choice) gives

$$
            d\ll 10^5+u^{-1}\log|V_{Q^{290}}|
              \le 10^5+h(\log X)^{290/10^5}/u .
$$

Since $\Delta(P,S)\ge\sqrt 2 D_0(S)>Q$, the initial segment of a geodesic supplies at least $\lfloor Q\rfloor+1$ distinct points in $V_Q$. For distinct $x,y\in V_Q$ use $x^{-1}y\in V_{2Q}$ and local multiplication to get

$$
 \|\pi(x)-\pi(y)\|\ge \|\pi(x^{-1}y)-I\|-Q^{-9}\ge 10^{-5}.
$$

Packing the operator norm unit ball of real dimension $2d^2$ yields

$$
                d^2\gg\log |V_Q|\ge\max\{u,h\}.
$$

Thus the additive constant in the dimension bound is absorbed, and comparison with $d^2\gg h$ gives the lower bound on $h$. Since $u/\log X\to\infty$, the last assertion follows. $\blacksquare$
