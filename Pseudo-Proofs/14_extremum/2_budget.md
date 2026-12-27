---
namespace: 14_extremum/2_budget
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../6_diameter/1_record.md
  - ../7_local/4_balls.md
  - ../12_coordinates/2_sections.md
  - 1_dimension.md
---

# A weighted extremal problem

There are two comparisons to make. Taking a section of much smaller order must save a fixed power of $X$. Enlarging the generating set at the same order must give slow growth. We separate their contributions to the budget.

---

<a id="14_extremum/2_budget::def::weight"></a>`def::weight` << [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Definition (Weight and budget).**
Use a common $X\to\infty$. Put $K=\log X$, $\lambda=\log K$, and define

$$
 L(u)=\lambda\log\lambda+(1+u)^{.0101}\quad(u\ge0),\qquad
 F(b,t)=\frac{a K}{\lambda}\big(K+\log b\big)
                + K\int_{\log t}^{K}\frac{du}{L(u)} .
$$

Here $a$ is a sufficiently large fixed constant. We use $b=\log|T|\le X$ for large groups $T$ and $t=\log|J|\ge1$ for symmetric generating sets containing $1$. The common upper limit $K$ in the integral is independent of the group. Uniformly,

$$
      \frac{a K^2}{\lambda}\le F(b,t)
          \le\frac{2a K^2}{\lambda}+O(K^{1.9899}) .
$$

The last bound follows by integrating $(1+u)^{-.0101}$.

---

<a id="14_extremum/2_budget::as::counterexample"></a>`as::counterexample` << [def::weight](#14_extremum/2_budget::def::weight), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [1_foundations/2_displacement::def::inverse_gap](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::inverse_gap), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Assumption (A sequence of violations).**
Assume the polynomial bound for alternating groups. At arbitrarily large integer scales $X$ suppose some large $T$ with $\log|T|\le X$ has $D_0(J)>\exp F(\log|T|,\log|J|)$. Choose a violating group $P$ of least order, of natural dimension $n$. On $P$ maximize

$$
       D_0(S)\exp(-F(B,\log|S|)),\qquad B=\log|P|.
$$

Use the displacement balls $V_s$ for this $S$ as in [word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data), with

$$
 H(s)=\log|V_s|,\qquad h=\log|S|,\qquad
 k=\log h,\qquad L_k=L(k),\qquad D=D_0(S)>\exp F(B,h).
$$

Fix $0<c<10^{-6}$, to be taken sufficiently small before choosing $a$, and put

$$
 w=c\lambda,\qquad \xi=e^{-w},\qquad
        \eta=e^{-2w},\qquad h_{\flat}=h e^{-L_k}.
$$

All estimates are for sufficiently large $X$ on the sequence. Constants implicit in bounds may depend on fixed exponents. We specify below where independence of $a,c$ is needed.

---

<a id="14_extremum/2_budget::lem::geometry"></a>`lem::geometry` << [as::counterexample](#14_extremum/2_budget::as::counterexample), [12_coordinates/2_sections::def::selected](../12_coordinates/2_sections.md#12_coordinates/2_sections::def::selected)

**Lemma (Dimension and order of the extremal group).**
Taking $a$ sufficiently large gives $\log n\gg K/\lambda$ and $\log B\gg K/\lambda$. The hypotheses for selected factors hold, and for every subgroup of $P$,

$$
         m\le K^c,\qquad n_i\ge e^{-2w}n,\qquad
              \sum_i n_i\le n,\qquad \log|T_i|\ge\exp(\lambda^{111})
$$

for its selected factors $T_i$.

**Proof.**
From [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) and [dimension](1_dimension.md#14_extremum/1_dimension::lem::dimension),

$$
      a K^2/\lambda\le \log D<\log\Delta(P)
             \le C K(\log(2n)+K/\lambda).
$$

Choose $a>3C$. The order bound $n^2\ll B$ of [support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support) now gives the second estimate. In particular $n\xi^2\to\infty$ and $\xi B/\exp(\lambda^{111})\to\infty$. Apply [stabilize](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::stabilize) and [natural](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::natural), using $c_0\xi\ge\xi^2$ eventually. $\blacksquare$

---

<a id="14_extremum/2_budget::lem::compare"></a>`lem::compare` << [as::counterexample](#14_extremum/2_budget::as::counterexample), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Lemma (Comparison at all orders).**
Let $T$ be large with $b=\log|T|< B$, or let $T$ be isomorphic to $P$. Let $J$ generate $T$ and be symmetric with $1\in J$. Write $t=\log|J|$.

1. One has

   $$
    \log(D_J/D)\le F(b,t)-F(B,h)
         =-\frac{aK}{\lambda}\log(B/b)
                      + K\int_{\log t}^k\frac{du}{L(u)} .
   $$

2. Given any fixed $R>0$, for $a$ sufficiently large depending on $R,c$,

   $$
     b<\xi B,\qquad t/b\ge h_\flat/B
                    \quad\Longrightarrow\quad \Delta(T,J)\le D X^{-3R}.
   $$

3. If $D_J\ge D X^{-r}$ with fixed $r\ge0$, let $H'(s)$ be the log sizes of the displacement balls for $J$. For $s\ge1$,

   $$
     \int_k^{\log H'(s)}\frac{du}{L(u)}
                         \le r+\frac{\log s}{K}.
   $$

   In particular $\log H'(X^{b_0})\le k+O_{b_0,r}(L_k)$ for each fixed $b_0\ge0$. For $J=S$ we have $V_1=S$, and if $\log s=o(K)$ then
   $\log H(s)\le k+3L_k(\log s)/K$.

**Proof.**

1. **Smaller and equal orders.**
   At smaller order, minimality bounds $D_J$ by $e^{F(b,t)}$ and we have $D>e^{F(B,h)}$. For a copy of $P$, use the maximizing property under the isomorphism. This proves the first assertion.

2. **Order saving.**
   Write $z=\log(B/b)>w$. If $\log t<k$, then $k-\log t\le z+L_k$. The average of $1/L(u)$ on $[\log t,k]$ is at most its average on $[0,k]$ by monotonicity. The latter is $O(1/L_k)$, since it is bounded both by $1/(\lambda\log\lambda)$ and by the average of $(1+u)^{-.0101}$. For $\log t\ge k$ the integral is nonpositive. Therefore

   $$
      \frac{1}{K}\log(D_J/D)
         \le -az/\lambda+O(1+z/L_k)\le-ac/2
   $$

   for $a$ large enough, with absolute constants in the first inequality. Use $\Delta(T,J)\le200 X D_J$ by [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) and choose $ac/2>3R+2$.

3. **Growth.**
   The displacement ball of radius $s$ contains $J$. Testing with its defining unit vector bounds the new inverse displacement constant below by $D_J/s$. Apply part 1 to this ball. The nonpositive order term may be omitted, giving the integral inequality.

   For every fixed $A>0$ we have $L(u)\le (1+A^{.0101})L_k$ for $k\le u\le k+A L_k$ and $X$ large, by subadditivity of the fractional power. Since $A/(1+A^{.0101})$ is unbounded, this gives the fixed-power estimate. For $S$, take $r=0$. At $s=1$ equality of sizes and $S\subseteq V_1$ give equality of sets. For $\log s=o(K)$, take $A=1$ to obtain the last bound. $\blacksquare$
