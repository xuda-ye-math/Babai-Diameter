---
namespace: 16_diameter/1_reduction
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/1_setup.md
  - ../6_diameter/3_socle.md
  - ../11_support/1_counting.md
  - ../11_support/2_minimum.md
  - ../11_support/3_probes.md
  - ../11_support/4_descent.md
  - ../14_extremum/1_dimension.md
  - ../14_extremum/2_budget.md
  - ../14_extremum/3_models.md
  - ../14_extremum/4_records.md
  - ../15_descent/2_fibers.md
---

# Removing order in one slow coordinate

The following argument is local to a single coordinate. Its long test words will never become letters of a later subgroup of $P$.

---

<a id="16_diameter/1_reduction::def::active"></a>`def::active` << [14_extremum/2_budget::as::counterexample](../14_extremum/2_budget.md#14_extremum/2_budget::as::counterexample), [14_extremum/3_models::def::scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action), [11_support/1_counting::as::single](../11_support/1_counting.md#11_support/1_counting::as::single)

**Definition (Active coordinate).**
Suppose $k>\lambda^{110}$. In any current pair $(\Gamma,Y)$ call a slow coordinate $i$ active if

$$
        \log|\alpha_iY|\ge\frac{h\exp(-k^{.0095})}{4\lceil K^c\rceil}.
$$

Use $T=T_i$ with natural dimension $n_i$, word balls $B_{i,t}$ and $H_i(t)=\log|B_{i,t}|$. Put $\rho=e^{-6w}$. Fix a symmetric $\mathcal D\subseteq B_{i,2}$ containing $1$ such that

$$
         p(x)\le\rho n_i
               \qquad(x\in\mathcal D^{\lceil K^{40}\rceil}).
$$

Here $p$ is projective support in $T$. We use the natural module $V$ over its full scalar field, of order $q_0$.

---

<a id="16_diameter/1_reduction::lem::window"></a>`lem::window` << [def::active](#16_diameter/1_reduction::def::active), [11_support/2_minimum::as::window](../11_support/2_minimum.md#11_support/2_minimum::as::window), [11_support/3_probes::def::rectangle](../11_support/3_probes.md#11_support/3_probes::def::rectangle)

**Lemma (A large common centralizer).**
There are an integer $s\in[X^6,X^{10}]$, a list of $O(\log K)$ elements $g_\nu\in\mathcal D^{\lceil K^{40}\rceil}$ and a flag $W\le U\le V$ with the following properties.

1. On $B_{i,v_* X^{4000}}$ there is a separated model and $p(x)\ge n_i K^{-1.01}$ for every $1\ne x\in B_{i,v_* X^6}$.

2. With hats denoting normalized representatives,

   $$
    \begin{gathered}
      W\le\sum_\nu\operatorname{im}(\widehat g_\nu-I),\qquad
      U^\circ\le\sum_\nu\operatorname{row}(\widehat g_\nu-I),\\
      r_{(W,U)}(\widehat x)\ll n_i/K^2
               \qquad(x\in\mathcal D^{\lceil K^2\rceil}).
    \end{gathered}
   $$

3. For $Z=B_{i,2s}\cap\bigcap_\nu C_T(g_\nu)$ and $H=\langle Z\rangle$ one has

   $$
           \log |q_H Z|\ge(1-o(1))H_i(s),\qquad E_0=o(H_i(s)).
   $$

   Here $q_H$ denotes the quotient by the soluble radical.

**Proof.**

1. **Long words.**
   Use [slow](../14_extremum/4_records.md#14_extremum/4_records::lem::slow) and [models](../14_extremum/3_models.md#14_extremum/3_models::lem::models) for this $T$ and $J_i$. The dimension is at most $X^3$ and the trace gap is fixed. Apply [long_support](../11_support/2_minimum.md#11_support/2_minimum::cor::long_support) with $v=v_*$.

2. **Tests.**
   Since $\rho=o(1)$, use [projective_probes](../11_support/3_probes.md#11_support/3_probes::cor::projective_probes) with $p_0=\rho n_i$ to obtain the tests and the flag. The tests have $J_i$-length at most $2\lceil K^{40}\rceil$.

3. **Counting.**
   In a largest coset of $T$ in $\alpha_iY$ take differences from one member. They belong to $J_i$, so $H_i(1)\ge\log|\alpha_iY|-O(K)$ by the outer index estimate in [slow](../14_extremum/4_records.md#14_extremum/4_records::lem::slow). By [models](../14_extremum/3_models.md#14_extremum/3_models::lem::models),

   $$
      H_i(X^{20})\le h\exp(O(L_k)),\qquad
      \log(H_i(X^{20})/H_i(1))=O(L_k).
   $$

   Indeed $k^{.0095}+w=o(L_k)$ in this range. Use consecutive intervals with ratio $u=\lceil K^{20}\exp(2k^{.36})\rceil$, starting at $X^6$ and ending by $X^{10}$. Their number is $\gg K/(\lambda+k^{.36})$, which dominates $L_k\sim k^{.0101}$ as $k\le K$. For some integer left endpoint $s$,

   $$
               H_i(us)\le 2H_i(s),\qquad b=H_i(s)\ge\exp(k-o(k)).
   $$

   In fact $\log b\ge k-k^{.0095}-w-O(1)$, so $E_0=o(b)$. We have $s\ge 40(2n_i^2+1)n_i^2$ since $n_i\le X$. All tests lie in $B_{i,s}$, $K^{-2}\le\rho\le1/200$, and part 1 supplies the minimum support in $B_{i,6s}$. Apply [conjugate_records](../11_support/1_counting.md#11_support/1_counting::cor::conjugate_records) to the list of tests. This gives

   $$
       \log |Z|\ge(1-O(\rho\lambda^2))b=(1-o(1))b .
   $$

   To pass to the quotient, apply [one_factor](../15_descent/2_fibers.md#15_descent/2_fibers::lem::one_factor) with $L=T$ and word balls $W_t=(B_{i,s})^{\lfloor t\rfloor}$. At radius $\exp(k^{.359})$ the log size is at most $2b$. The separated model at $J_i$-radius $X^{415}$ from [models](../14_extremum/3_models.md#14_extremum/3_models::lem::models) covers $W_{X^{405}}$. Its dimension satisfies $d\le h\exp(k^{.012})\le e^{2k}$ and $\log(d/b)\le 2 k^{.012}$. Each nonempty fiber in $Z$, translated into the radical by a member of the fiber, is a soluble subset of $B_{i,4s}$, so it has log size at most $b k^{-.04}$. This proves part 3. $\blacksquare$

---

<a id="16_diameter/1_reduction::lem::section"></a>`lem::section` << [def::active](#16_diameter/1_reduction::def::active), [6_diameter/3_socle::def::coordinates](../6_diameter/3_socle.md#6_diameter/3_socle::def::coordinates), [14_extremum/3_models::def::scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales)

**Lemma (A short section fixing the two ends).**
With the data of [window](#16_diameter/1_reduction::lem::window) there is a symmetric set $\mathcal Y\subseteq B_{i,v_*}$ containing $1$ such that $\langle\mathcal Y\rangle$ maps onto a nonabelian simple group of log order at least $\eta B$. Each $y\in\mathcal Y$ has a representative fixing $W$ pointwise and acting trivially on $U^\circ$ in the dual action.

**Proof.**
Use the socle coordinates for $H$ with letters $Z$. Write $U_j$ for the simple factors of the socle of $q_H H$. As $2s\le X^{12}$ and $E_0=o(\log|q_H Z|)$, apply [record](../14_extremum/4_records.md#14_extremum/4_records::lem::record) with test set $Z$ itself. There is an element $x$ of $Z$-length at most $Q^{1/4}$ with image in the socle. All large factors in its support satisfy the density condition of [compare](../14_extremum/2_budget.md#14_extremum/2_budget::lem::compare).

Every supported factor of log order below $\eta B$ has conditional diameter at most $D_1$. For a large factor this follows from $\eta<\xi$ and the comparison, and for a small factor from [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections). By the last assertion of [record](../14_extremum/4_records.md#14_extremum/4_records::lem::record), some supported factor $U_{j_*}$ has log order at least $\eta B$. Use [remove](../6_diameter/3_socle.md#6_diameter/3_socle::lem::remove) to retain that factor and remove all supported factors of log order below $\eta B$. The resulting element $x_0$ has $Z$-length at most $Q^2D_1$.

Let $H_0$ be the full inverse image in $H$ of the product of the $U_j$ with log order at least $\eta B$. This product lies inside the socle. Write $\widetilde H_0$ for its further inverse image in the natural cover of $T$. The kernel from $\widetilde H_0$ to the product is soluble, being a central extension of the soluble radical. Every lift of every element of $H$ commutes with each $\widehat g_\nu$ as a matrix. Indeed conjugation preserves the normalized representative by uniqueness of the eigenvalue of geometric multiplicity greater than $n_i/2$.

For each test separately, consider the action of $\widetilde H_0$ on its image space $\operatorname{im}(\widehat g_\nu-I)$ or on its row space in the dual. These spaces are invariant by commutation. By the order formulas for classical groups<sup>[Wilson](../references.md#references::ref::Wilson)</sup>, the log order of either action is at most

$$
          (\rho n_i)^2\log q_0\ll \rho^2\log|T|
                             \le e^{-12w}B=o(\eta B).
$$

After quotienting by the image of the soluble kernel, the action is a quotient of the indicated product of simple groups. Any nontrivial quotient has log order at least $\eta B$. Thus each such action is soluble.

Apply [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) separately to each action image. Each image has log order $o(\eta B)\le X$, so the same $\ell_0=\lceil4\log_2 X\rceil$ suffices for all of them. It follows that the group $\widetilde H_0^{(\ell_0)}$ fixes all the image spaces and dual row spaces pointwise, hence also $W$ and $U^\circ$.

It remains to obtain short elements in this derived group. Take the socle generators $\mathcal C$ from [base](../6_diameter/3_socle.md#6_diameter/3_socle::lem::base) for $H,Z$. They have $Z$-length at most $Q^{1/10}$. Their lifts normalize $\widetilde H_0$ and every term in its derived series, since their images belong to the socle. Start with any lift of $x_0$. At each step replace the current lift by its commutator with a conjugate of itself by a lift of a word of length at most $\lceil 2X\rceil$ in $\mathcal C$. By [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) in $U_{j_*}$, we can keep the projection onto this factor nontrivial. Each step advances one derived term.

After $\ell_0$ steps take all conjugates by lifts of words of length at most $\lceil2X\rceil$ in $\mathcal C$, their inverses and the identity. Project to $T$ to obtain $\mathcal Y$. Its generated group maps onto $U_{j_*}$ by the same normal generation lemma. For the $Z$-length of the projected commutators the recursion is

$$
        l_0\le Q^2D_1,\qquad l_{r+1}\le4l_r+4\lceil 2X\rceil Q^{1/10}.
$$

Since $4^{\ell_0}\le4X^8$, even the final conjugates have $Z$-length at most $Q^2D_1 X^{20}$. Their $J_i$-length is at most $2s Q^2D_1 X^{20}\le v_*$ by [scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales). $\blacksquare$

---

<a id="16_diameter/1_reduction::prop::drop"></a>`prop::drop` << [def::active](#16_diameter/1_reduction::def::active), [11_support/3_probes::def::rectangle](../11_support/3_probes.md#11_support/3_probes::def::rectangle), [11_support/2_minimum::as::window](../11_support/2_minimum.md#11_support/2_minimum::as::window)

**Proposition (Order loss at an active coordinate).**
For $D'=\langle\mathcal D\rangle$,

$$
               \log |D'/\operatorname{Rad}(D')|
                          \le \log|T|-\eta B .
$$

**Proof.**
Use [window](#16_diameter/1_reduction::lem::window) for the long model, the minimum support and the bound on the ranks in the flag. By [section](#16_diameter/1_reduction::lem::section), $\mathcal Y\subseteq B_{i,v_*}$ has representatives fixing the two ends of that flag. We have $\mathcal D\subseteq B_{i,2}\subseteq B_{i,v_*}$. Apply [order_drop](../11_support/4_descent.md#11_support/4_descent::thm::order_drop) with $v=v_*$ and the simple quotient of $\langle\mathcal Y\rangle$ constructed in that lemma. Taking logarithms gives the result. $\blacksquare$
