---
namespace: 16_diameter/2_endpoint
imports:
  - ../12_coordinates/2_sections.md
  - ../12_coordinates/3_adjoint.md
  - ../14_extremum/2_budget.md
  - ../14_extremum/3_models.md
  - ../14_extremum/4_records.md
  - ../15_descent/1_data.md
  - ../15_descent/2_fibers.md
  - ../15_descent/7_powers.md
  - 1_reduction.md
---

# Descent of the total order

We keep a subset of the original terminal letters throughout. Its differences act by inner automorphisms at every earlier level. This gives short words at the original scale and permits a single soluble coset estimate there.

---

<a id="16_diameter/2_endpoint::def::sequence"></a>`def::sequence` << [15_descent/7_powers::def::terminal](../15_descent/7_powers.md#15_descent/7_powers::def::terminal), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action), [12_coordinates/2_sections::def::selected](../12_coordinates/2_sections.md#12_coordinates/2_sections::def::selected), [12_coordinates/3_adjoint::def::cost](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::def::cost)

**Definition (Successive alphabets).**
Start with a terminal pair $(\Gamma_0,Y_0)$. At level $l$ use subscripts $l$ for its current data, writing $A_{l,0}$ for the selected inner product in $A_l$, and $C_{l,s}$ for the inner part of the word ball in $\Sigma_l$. Set

$$
       r_*=\lfloor e^{2w}\rfloor+1,\qquad
       b_l=\sum_i\log|T_{l,i}| .
$$

First choose a coset of $A_{0,0}$ maximizing the number of distinct elements of $\Sigma_0=\alpha_0Y_0$ in that coset. Lift each of these elements once to $Y_0$ to obtain $\mathcal A_0$. Given $\mathcal A_l$, set

$$
 \begin{gathered}
       D_l=\mathcal A_l^{-1}\mathcal A_l,\qquad
       J_l=\langle D_l\rangle,\qquad
       \Gamma_{l+1}=J_l^\circ,\qquad
       Y_{l+1}=\Gamma_{l+1}\cap D_l^{2d_0+1}.
 \end{gathered}
$$

Here $J_l^\circ$ fixes the selected factors of $J_l$ as in [stabilize](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::stabilize). Retain a largest intersection of $\mathcal A_l$ with a left coset of $\Gamma_{l+1}$, and take $a$ in that intersection. Among all $x$ in that intersection retain a largest class according to $\alpha_{l+1}(a^{-1}x)$ modulo $A_{l+1,0}$, calling it $\mathcal A_{l+1}$.

---

<a id="16_diameter/2_endpoint::lem::nesting"></a>`lem::nesting` << [def::sequence](#16_diameter/2_endpoint::def::sequence), [14_extremum/2_budget::as::counterexample](../14_extremum/2_budget.md#14_extremum/2_budget::as::counterexample)

**Lemma (Nested short differences).**
The construction gives current pairs up to level $r_*$. Uniformly for $0\le l\le r_*$,

$$
 \begin{gathered}
    \Gamma_{l+1}\le\Gamma_l,\qquad \alpha_l(\Gamma_{l+1})\le A_{l,0}
                 \quad(l<r_*),\\
    D_l\subseteq Y_l^2,\qquad \alpha_l(D_l)\subseteq A_{l,0},\qquad
    \log|\mathcal A_l|\ge f_0-O((l+1)E_1)=(1-o(1))f_0 .
 \end{gathered}
$$

All elements of $\mathcal A_l$ have distinct $\alpha_0$-images. For every $z\in D_l^{\lceil K^{40}\rceil}$ one has $\ell_l(z)\le n^3 e^{-12w}$.

**Proof.**
At level zero the choice costs $O(E_1)$ in log size by [action](../14_extremum/4_records.md#14_extremum/4_records::def::action), and differences are inner. Inductively $J_l\le\Gamma_l$ has inner image. All candidates lie in one left coset of $J_l$ since their differences are in it. Passing to one coset of $\Gamma_{l+1}$ costs at most $\log d_0$ by [stabilize](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::stabilize). The same lemma supplies stability and generation by $Y_{l+1}$. The final choice costs $O(E_1)$ and ensures

$$
        D_{l+1}\subseteq \Gamma_{l+1}\cap D_l\subseteq Y_{l+1},
        \qquad \alpha_{l+1}(D_{l+1})\subseteq A_{l+1,0}.
$$

As all $\mathcal A_l\subseteq\mathcal A_0$, one has $Y_{l+1}\subseteq Y_0^{4d_0+2}$, with no iteration of this length multiplier. Since $\log d_0=O(K^c\lambda)$, the terminal bound on $Y_0$ gives $Y_{l+1}\subseteq V_X$. Moreover $r_* E_1=O(K^{1+3c})=o(f_0)$ because $k>\lambda^{110}$. This proves the length and size claims.

For the last assertion $z$ belongs to $D_j^{\lceil K^{40}\rceil}$ at every level $j\le l$, so all its images are inner. Its initial image belongs to $C_{0,2\lceil K^{40}\rceil}$. Thus $\ell_0(z)\le n^3 e^{-12w}$. Apply [allocate](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::lem::allocate) successively to get the required bound. $\blacksquare$

---

<a id="16_diameter/2_endpoint::lem::active"></a>`lem::active` << [def::sequence](#16_diameter/2_endpoint::def::sequence), [16_diameter/1_reduction::def::active](1_reduction.md#16_diameter/1_reduction::def::active), [15_descent/1_data::def::range](../15_descent/1_data.md#15_descent/1_data::def::range)

**Lemma (Availability of a coordinate).**
For each $0\le l<r_*$ there is an active coordinate $i$ of $(\Gamma_l,Y_l)$ for which $\mathcal D=\alpha_{l,i}D_l$ satisfies the support hypothesis of [active](1_reduction.md#16_diameter/1_reduction::def::active).

**Proof.**
Take $a_l\in\mathcal A_l$ and put $W_l=a_l^{-1}\mathcal A_l\subseteq D_l$. By [nesting](#16_diameter/2_endpoint::lem::nesting) the map $\alpha_0$ is injective on $W_l$, with image in $C_{0,2}$. A fiber of $q_{\Gamma_l}$ in $W_l$ lies in a coset of $\operatorname{Rad}\Gamma_l$, whose image under $\alpha_0$ is a soluble coset in $A_0$ (here the full action at level zero). Use [prefix](../15_descent/2_fibers.md#15_descent/2_fibers::lem::prefix) at the terminal pair. Each such fiber has log size $O(f_0 k^{-.04})$, so

$$
                    \log|q_{\Gamma_l} W_l|\ge (1-o(1))f_0.
$$

Since $W_l\subseteq Y_l^2$, apply [fibers](../14_extremum/4_records.md#14_extremum/4_records::cor::fibers) at the current pair. As $E_0=o(f_0)$ by [errors](../15_descent/1_data.md#15_descent/1_data::lem::errors) at level zero, we get

$$
       (1-o(1))f_0\le\log|\pi_l\alpha_l W_l|
                  \le 2\sum_{i\ {\rm slow}}\log|\alpha_{l,i}Y_l| .
$$

There are at most $\lceil K^c\rceil$ coordinates by [geometry](../14_extremum/2_budget.md#14_extremum/2_budget::lem::geometry). Some slow one has log size at least $f_0/(4\lceil K^c\rceil)$, giving activity.

The differences have inner image and lie in $Y_l^2$, so $\mathcal D\subseteq B_{i,2}$ by [slow](../14_extremum/4_records.md#14_extremum/4_records::lem::slow) at this level. For a product of $\lceil K^{40}\rceil$ such images, lift to the corresponding product $z$ of differences. By [rank_bounds](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::lem::rank_bounds), [nesting](#16_diameter/2_endpoint::lem::nesting) and $n_{l,i}\ge ne^{-2w}$,

$$
          \frac{p(\alpha_{l,i}z)}{n_{l,i}}
             \le\frac{\ell_l(z)}{n_{l,i}^3}
             \le e^{-6w}.
$$

This proves the support hypothesis. $\blacksquare$

---

<a id="16_diameter/2_endpoint::prop::impossible"></a>`prop::impossible` << [def::sequence](#16_diameter/2_endpoint::def::sequence), [14_extremum/2_budget::as::counterexample](../14_extremum/2_budget.md#14_extremum/2_budget::as::counterexample), [14_extremum/3_models::def::scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales)

**Proposition (Exclusion of the larger range).**
There is no terminal pair for sufficiently large $X$ along the sequence of violations with $k>\lambda^{110}$.

**Proof.**
At level $l<r_*$ put $G_i=\alpha_{l,i}J_l\le T_{l,i}$. For the coordinate given by [active](#16_diameter/2_endpoint::lem::active), apply [drop](1_reduction.md#16_diameter/1_reduction::prop::drop) to get

$$
                 \log|G_i/\operatorname{Rad}G_i|
                          \le\log|T_{l,i}|-\eta B.
$$

We claim that $b_{l+1}\le\sum_i\log|G_i/\operatorname{Rad}G_i|$. By [nesting](#16_diameter/2_endpoint::lem::nesting) and [factor_through](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::factor_through), $A_{l+1}$ is an image of $\alpha_l(\Gamma_{l+1})\le\prod_i G_i$. The intersection of this subgroup with $\prod_i\operatorname{Rad}G_i$ is soluble and normal in the subgroup. Its image in $A_{l+1}$ is trivial. Indeed a soluble normal subgroup there meets the selected inner product trivially, hence centralizes it, and each inner group has trivial centralizer in its automorphism group. This proves the claim since $A_{l+1}$ contains that product.

Using the trivial upper bound $\log |T_{l,i}|$ in all other coordinates gives $b_{l+1}\le b_l-\eta B$. But $b_0\le B$ and $r_*>\eta^{-1}$. Thus $b_{r_*}<0$, a contradiction. $\blacksquare$
