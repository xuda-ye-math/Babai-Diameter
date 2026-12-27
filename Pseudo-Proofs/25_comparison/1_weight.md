---
namespace: 25_comparison/1_weight
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../6_diameter/1_record.md
  - ../6_diameter/3_socle.md
  - ../6_diameter/5_diameter.md
  - ../7_local/4_balls.md
  - ../12_coordinates/1_modules.md
  - ../12_coordinates/2_sections.md
  - ../14_extremum/1_dimension.md
---

# The three terms in the diameter bound

We use the preliminary diameter bound of [diameter](../6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) at the actual order of a group. For the new induction we allow a slightly larger ambient parameter. This gives room for local matrix models even at the largest initial volume. We charge changes in order, natural dimension and generating set separately.

---

<a id="25_comparison/1_weight::def::scales"></a>`def::scales` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Definition (Two ambient parameters).**
Fix $0<t\le10^{-6}$. For an integer $Z_b\to\infty$ use

$$
 \begin{gathered}
 K_b=\log Z_b,\quad \ell_b=1+\log(1+K_b),\quad
 X=\lceil Z_b^{\ell_b}\rceil,\quad K=\log X,\quad \lambda=\log K,\\
 \delta=\tfrac12-500t,\quad w=K^\delta,\quad
 L=K^{\delta+2t},\quad L_-=K^{\delta+1.5t},\quad \xi=e^{-w}.
 \end{gathered}
$$

All groups in the extremal problem have log order at most $Z_b$. We use $X$ for the classification into large and small groups and for lengths and errors. The constants in asymptotic estimates may depend on $t$ and on fixed exponents of the ambient parameters. All bounds along sequences are uniform in choices satisfying the stated hypotheses.

For the iteration use

$$
 \begin{gathered}
 J_*=\lceil24/t\rceil,\qquad \kappa=K^{-.3t},\qquad \sigma=K^{-.4t},
 \\
 M=\lceil\exp K^{.5+400t}\rceil,\quad u_*=\lceil\exp K^{.5+450t}\rceil,
 \quad \mathcal M=M^2,\quad L'=10M^4,\quad U=M^{50000}.
 \end{gathered}
$$

Radii of powers of a set are rounded down. In defining a permitted length by an exponential we may round up. Products of integer lengths are taken before any further rounding.

---

<a id="25_comparison/1_weight::def::weight"></a>`def::weight` << [def::scales](#25_comparison/1_weight::def::scales), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [6_diameter/3_socle::as::range](../6_diameter/3_socle.md#6_diameter/3_socle::as::range), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Definition (Order, dimension and volume).**
Under the alternating group assumption let $C_0\ge 10^4$ be the exponent for the section range in [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections) and $C_L$ the exponent in [large_window](../7_local/4_balls.md#7_local/4_balls::lem::large_window) at accuracy $1000$. Set $Q=X^{C_0}$ and $F=100$. Choose fixed integers

$$
 R_0>10^6(J_*+1)(F+C_0+C_L+10^5),\quad R=2R_0.
$$

Increasing these constants in this order is allowed before choosing an extremum. For a large simple group $T$ of natural dimension $n_T$ and a symmetric generating set $J$ containing $1$, put $b=\log|T|$ and $u=\log|J|$. Define

$$
 \begin{aligned}
 \Phi(T,u)
  ={}&100R\,\frac K w(K+\log b)\\
    &+2^{40}R K\min(\log n_T,10w)
      +\frac K L(K-\log u).
 \end{aligned}
$$

Here $1\le u\le b\le Z_b$ and $0<\delta<1/2$. Consequently

$$
 100R K^{2-\delta}\le\Phi(T,u)
       \ll_t K^{2-\delta}+K^{1+\delta}+K^2/L\ll_t K^{2-\delta}.
$$

---

<a id="25_comparison/1_weight::as::extremal"></a>`as::extremal` << [def::weight](#25_comparison/1_weight::def::weight), [def::scales](#25_comparison/1_weight::def::scales), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data), [1_foundations/2_displacement::def::inverse_gap](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::inverse_gap), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)

**Assumption (Extremal sequence for a contradiction).**
Assume the polynomial estimate for alternating groups. Suppose there are arbitrarily large $Z_b$ for which a large simple group $T$ of log order at most $Z_b$ has a symmetric generating set $J$ containing $1$ with $D_J>\exp\Phi(T,\log|J|)$. For each such $Z_b$ choose a violating group $P$ of smallest order. Among the symmetric generating sets of $P$ containing $1$ choose $S$ maximizing $D_S\exp(-\Phi(P,\log|S|))$. Write

$$
 \begin{gathered}
 B=\log|P|,\quad n=n_P,\quad h=\log|S|,\quad k=\log h,\quad
 D=D_S,\quad D_*=DX^{-R_0},\quad D_1=DX^{-10R},\\
 B_s=S^{\lfloor s\rfloor},\qquad H(s)=\log|V_s|,
 \qquad \rho_j=nK^{-.1tj}\quad(0\le j\le J_*),
 \end{gathered}
$$

with $V_s$ the displacement balls for $S$. In particular $B_s\subseteq V_s$. When applying a local result with a parameter also called $D$, we write $D_{\rm par}$ for $D_S$.

---

<a id="25_comparison/1_weight::lem::size"></a>`lem::size` << [as::extremal](#25_comparison/1_weight::as::extremal), [def::scales](#25_comparison/1_weight::def::scales), [def::weight](#25_comparison/1_weight::def::weight), [12_coordinates/2_sections::def::selected](../12_coordinates/2_sections.md#12_coordinates/2_sections::def::selected), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Lemma (Sizes and selected factors).**
One has

$$
 k\le K_b=o(K),\quad
 100R K^{2-\delta}\le\log D\ll(\log B)^2,\qquad
 \log B-w\gg K^{.75}.
$$

All the thresholds $D X^{-c}$ with $c$ fixed dominate every fixed power of $X$. Every large socle factor of a subgroup of $P$ modulo its radical has natural dimension at most $n$. Once $n>e^{10w}$, the selected factors at threshold $\xi B$ of every subgroup are large, have the defining characteristic of $P$ and satisfy

$$
  m\le e^w,\qquad \log|T_i|\ge e^{-w}B,\qquad
  n_i\ge e^{-2w}n,\qquad \sum_i n_i\le n.
$$

**Proof.**
The first comparison follows from $h\le Z_b$ and $K\sim K_b\ell_b$. For the second use the extremal inequality and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) followed by [diameter](../6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) at the actual parameter $\lceil B\rceil$. In particular $B$ tends to infinity, since bounded order gives bounded diameter. Now $1-\delta/2=.75+250t$ and $w=o(K^{.75})$. For the dimension bound use [central_dimension](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::central_dimension) with $x=1$. If $n>e^{10w}$ then $n\xi^2>e^{8w}$ and $\xi B/K^2\to\infty$. Apply [stabilize](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::stabilize) and [natural](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::natural). The absolute lower factor $c_0\xi$ there exceeds $\xi^2$ eventually. $\blacksquare$

---

<a id="25_comparison/1_weight::lem::comparison"></a>`lem::comparison` << [as::extremal](#25_comparison/1_weight::as::extremal), [def::weight](#25_comparison/1_weight::def::weight), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Lemma (Comparisons at the extremum).**
Let $T$ be large of order less than $|P|$ and dimension $n_T\le n$, or isomorphic to $P$ with its natural dimension. With $J,b,u$ as in [weight](#25_comparison/1_weight::def::weight), put $z=\log(B/b)$ and $a_T=\min(\log n_T,10w)$. Then

1. The inverse displacement constants satisfy

   $$
   \frac{\log(D_J/D)}K
        \le -100R z/w+2^{40}R(a_T-a_P)+\frac{k-\log u}L .
   $$

2. If $u/b\ge h e^{-L}/B$, either of the following conditions implies $\Delta(T,J)\le D_1$.
   * $b<\xi B$.
   * $n\le e^{10w}$ and $n_T\le(1-2^{-32})n$.

3. If $D_J\ge DX^{-r}$, $r\ge0$, the log size $H'(s)$ of its displacement ball satisfies

   $$
     \log H'(s)\le k+L(r+(\log s)/K) \qquad(s\ge1).
   $$

   In particular $V_1=S$, and $\log(H(s)/h)\le L(\log s)/K$.

4. Under the same lower bound, $\log(D_T^+/D_J)\le K(r+k/L)$.

**Proof.**

1. **Potential difference.** For smaller order the choice of $P$ gives $D_J\le e^{\Phi(T,u)}$. For an isomorphic copy transport the generating set to $P$ and use maximality. Both comparisons bound $\log(D_J/D)$ by $\Phi(T,u)-\Phi(P,h)$.

2. **Saving a fixed power.** The density hypothesis gives $k-\log u\le z+L$. Thus the order and volume terms together are at most $1-(100R-w/L)z/w$. For $z>w$ this is below $-10R-3$. In the second case add $2^{40}R\log(1-2^{-32})\le-256R$ to the upper bound $1$. Use $\Delta(T,J)\le200X D_J$ from [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison).

3. **Displacement balls.** The ball at $s$ contains $J$. Testing on the minimizing vector for $J$ gives its inverse displacement constant at least $D_J/s$. Apply part 1 to the ball and discard the nonpositive first two terms. For $S$ take $r=0$ and use containment at $s=1$ to deduce equality.

4. **Worst generating set.** For any generating set in the maximum defining $D_T^+$, part 1 gives the upper bound $Kk/L$ for the log ratio with $D$. Subtract the lower bound for $\log(D_J/D)$. $\blacksquare$
