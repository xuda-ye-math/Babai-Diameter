---
namespace: 15_descent/5_step
imports:
  - ../12_coordinates/3_adjoint.md
  - ../14_extremum/4_records.md
  - 1_data.md
  - 2_fibers.md
  - 3_balls.md
  - 4_tests.md
---

# One reduction of the adjoint rank bound

Within a stage we either enlarge the letters, take a subgroup in a centralizer, or complete the stage using a set of low rank. Every change is carried out on a subgroup of $P$. Lengths in the current letters are accounted for separately from test radii in a single simple factor.

---

<a id="15_descent/5_step::def::stage"></a>`def::stage` << [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action), [12_coordinates/3_adjoint::def::cost](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::def::cost), [15_descent/3_balls::def::batch](3_balls.md#15_descent/3_balls::def::batch)

**Definition (Stage parameters).**
Fix a starting bound $\rho>0$ for the weighted adjoint rank. Set $r=\kappa\rho$ with

$$
 \begin{array}{c|cc}
    &\kappa&\sigma\\ \hline
    k\le\lambda^{110}&1/2&\sigma_0\\
    k>\lambda^{110}& k^{-.0001}&k^{-.0002}
 \end{array}
$$

Here $\sigma_0>0$ is an absolute constant chosen small enough for the use of [compress](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::cor::compress) below. During the stage $\rho,\sigma,\kappa$ stay fixed. The available upper bound $a'$ begins at $\rho$ and decreases when passing to centralizers. If $a'\le r$ or $N\le r$ the stage is complete. When $N>r$ we require $\sigma\rho\ge NK^{-12}$.

For a target integer radius $M$ with $\log M\ge K^{.45}$ put

$$
   \mathcal M=M^2,\qquad L'=10\mathcal M^2,\qquad U=M^{C_U},
$$

where $C_U$ is a fixed integer greater than $20+2C_*'$ for the compression corollary. We require the additional upper bound $U=X^{o(1)}$ on the chosen radius.

All the following operations are subject to the volume requirements<sup>[range](1_data.md#15_descent/1_data::def::range)</sup> and $Y\subseteq V_X$ at the current and any intermediate pair. Before each operation require $Y^U\subseteq V_X$, covering all letters lifted in a restriction. In the smaller range we also require the batch bounds on letters and volume<sup>[batch](3_balls.md#15_descent/3_balls::def::batch)</sup>. These are prefix conditions. The length and volume costs of each operation will permit their verification up to and including any prospective first failure.

---

<a id="15_descent/5_step::lem::restart"></a>`lem::restart` << [def::stage](#15_descent/5_step::def::stage), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action), [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range)

**Lemma (Passing a compressed set to the next stage).**
Suppose $\log|\Sigma^U|\le2f$ and a symmetric set $Z\subseteq C_{2L'}$ containing $1$ satisfies $\log |Z|\ge f/(2k^5)$. Assume every product of at most $\mathcal M$ conjugates of elements of $Z$ by elements of $\Sigma^{\mathcal M}$ has $\ell\le r$. There is a new stable pair with

$$
        Y'\subseteq Y^U,\qquad f'\ge f/(2k^{10}),\qquad
                \ell'\le r\quad\text{on } C'_M .
$$

There are two intermediate generating sets $Y_+$ and $\widetilde Y$ for $\Gamma$. Each lies in $Y^U$ and its image under the full action has log size at least $f/(2k^5)$. Also $N'\le N$.

**Proof.**
Choose at most $4X+1$ letters of $Y$ generating $\Gamma$, including $1$ and inverses, by successive doublings of subgroup order. Call this auxiliary list $Y_0$. It is used only inside the following construction. Adjoin to it lifts of $Z$ in $Y^{2L'}$, their inverses and $1$, obtaining $Y_+$ with image $\Sigma_+$. For $T=\lceil\exp(k^{.40})\rceil$ we have $2L'T\le U$. Thus

$$
       f/(2k^5)\le\log|\Sigma_+|\le \log|\Sigma_+^T|\le2f .
$$

Let $b=\lceil\exp(k^{.36})\rceil$. Among consecutive powers of $b$ up to $T$ take a left endpoint $t_0$ with $\log|\Sigma_+^{bt_0}|\le2\log|\Sigma_+^{t_0}|$. Indeed there are $\gg k^{.04}$ intervals and the log of the total ratio of log sizes is $O(\log k)$.

Use the same group with letters $\widetilde Y=Y_+^{t_0}$, full action $\alpha$ and log size $\widetilde f=\log|\Sigma_+^{t_0}|$. Take one word of length at most $t_0$ for each image, moving auxiliary letters to the right. The number of possible right factors is at most $(4X+1)^{t_0}$. Fix a most frequent one and remove it. The remaining products form a subset of $A_0\cap(\alpha\widetilde Y)^2$, each a product of at most $t_0$ conjugates of $Z$ by $\Sigma^{t_0}$. Their log size is at least

$$
                 \widetilde f-O(K t_0)=(1-o(1))\widetilde f
$$

by [errors](1_data.md#15_descent/1_data::lem::errors) for the original letters.

With the new letters $\widetilde Y$ and their own slow factors, [prefix](2_fibers.md#15_descent/2_fibers::lem::prefix) in the larger range, or [batch_bounds](3_balls.md#15_descent/3_balls::lem::batch_bounds) in the smaller, bounds the log size in each soluble coset by $o(\widetilde f)$. Use [restrict](1_data.md#15_descent/1_data::lem::restrict) with $l=2$ on the remaining products. We obtain $f'\ge(1-o(1))\widetilde f$, the required volume bound. The letters have length at most $4(2d_0+1)t_0 L'\le U$ in $Y$. Here $\log d_0=O(K^c\lambda)$ and $\log t_0\le 2K^{.40}$.

For a word of length at most $M$ in these letters the old action is a product of at most $(2d_0+1)t_0 M\le\mathcal M$ conjugates of $Z$ of the permitted type, since $Z=Z^{-1}$. Its old rank is at most $r$. For words acting by inner automorphisms on the new selected product, [allocate](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::lem::allocate) transfers this bound. This also gives $N'\le N$. $\blacksquare$

---

<a id="15_descent/5_step::lem::operation"></a>`lem::operation` << [def::stage](#15_descent/5_step::def::stage), [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action), [15_descent/4_tests::def::tests](4_tests.md#15_descent/4_tests::def::tests), [12_coordinates/3_adjoint::def::cost](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::def::cost)

**Lemma (A stage operation).**
Suppose $N>r$ and $a'>r$. For any integer $q\ge M$ with $\ell\le a'$ on $C_{2Uq}$, at least one of the following operations is available. All have $Y'\subseteq Y^U$ and $N'\le N$.

1. Enlarge the letters with $f'>2f$ and keep the bound $a'$ on $C'_q$.
2. Restrict to a centralizer with $f'\ge f/(5k^2)$ and $\ell'\le a'-\sigma\rho/64$ on $C'_q$.
3. Finish with $f'\ge f/(2k^{10})$ and $\ell'\le r$ on $C'_M$.

The tests selecting an operation do not depend on $q$. In the last operation the rank conclusion uses only the compressed set, even if the preceding bound was available on a shorter interval.

**Proof.**

1. **Growth.**
   If $\log|\Sigma^U|>2f$, use $Y'=Y^U$ in the same group. The full action is unchanged and $C'_q\subseteq C_{Uq}$. This proves the first alternative. Otherwise take the interval of [tests](4_tests.md#15_descent/4_tests::def::tests) and put

   $$
      \mathcal D=\{x\in C_{L'}:\ell(x)\le\sigma\rho\},
      \qquad \mathcal D_0=\mathcal D\cap C_{2v},\qquad
                          \mathcal N=\beta(\mathcal D_0).
   $$

   The set $\mathcal N$ is symmetric and contains the identity. The interval is available because $\exp(k^{.40})\le U$.

2. **Centralizers.**
   If some $x\in C_{L'}\setminus\mathcal D$ satisfies

   $$
      \log|C_\Lambda(\beta(x))\cap\mathcal V_v|>f_* k^{-.035},
   $$

   apply [central_lifts](1_data.md#15_descent/1_data::lem::central_lifts) to get a set $Z\subseteq C_{4v}$ of log size at least $f_* k^{-.035}-O(E_0+E_1)$ centralizing the linear lifts. This includes $\beta(x)=1$. In the larger range [prefix](2_fibers.md#15_descent/2_fibers::lem::prefix) gives soluble coset cost $O(f k^{-.04})=o(f_* k^{-.035})$, since $4v\le\exp(k^{.33})$ and the volume at $U$ is bounded. In the smaller range use [batch_bounds](3_balls.md#15_descent/3_balls::lem::batch_bounds).

   If no such $x$ exists and $\log|\mathcal N|\le f/k^5$, every element of $\mathcal V_v\setminus\mathcal N$ has the centralizer bound in [coordinate](4_tests.md#15_descent/4_tests::lem::coordinate), since each of its $C_{2v}$ lifts lies outside $\mathcal D$. By [second_threshold](4_tests.md#15_descent/4_tests::lem::second_threshold) choose $z\in\mathcal V_u\setminus\mathcal N$ with log centralizer size greater than $f_*/k^2$ in $\mathcal V_u$, and lift it to $x\in C_{2u}$. In particular $\ell(x)>\sigma\rho$. Now [central_lifts](1_data.md#15_descent/1_data::lem::central_lifts) at $u$ gives $Z\subseteq C_{4u}$ of log size at least $f_*/k^2-O(E_0+E_1)$.

   In the latter case a soluble coset intersects $Z$ in log size at most $f/k^3+O(E_0)$ in the larger range. Indeed divide by one member on the left and project by $\beta$. The image lies in $\mathcal V_{4u}$ and generates a soluble group, so use the second assertion of [second_threshold](4_tests.md#15_descent/4_tests::lem::second_threshold) and the fiber estimate [fibers](../14_extremum/4_records.md#14_extremum/4_records::cor::fibers). In the smaller range [batch_bounds](3_balls.md#15_descent/3_balls::lem::batch_bounds) suffices again.

   In both cases use [restrict](1_data.md#15_descent/1_data::lem::restrict) on $Z$ with $l=4v$ or $4u$ respectively. By [errors](1_data.md#15_descent/1_data::lem::errors) this gives $f'\ge f/(5k^2)$, and $4v(2d_0+1)\le U$. The whole new group has inner old actions commuting with the fixed linear lifts of $x$. If $y$ is a new word of length at most $q$ acting by inner automorphisms on the new selected factors, then $\alpha(y),x\alpha(y)$ lie in $C_{2Uq}$ since $L'\le Uq$. Apply [drop](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::lem::drop) to obtain the second alternative.

3. **Compression.**
   It remains to consider the case where the first centralizer test fails and $\log|\mathcal N|> f/k^5$. We construct the set required by [restart](#15_descent/5_step::lem::restart).

   If $\log|\mathcal D|\ge f/20$, use [compress](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::cor::compress) with ranks $p=\sigma\rho$, $r=\kappa\rho$, radius $\mathcal M$ and input length $L'$. Indeed $p\ge NK^{-12}$, $r<N$, $U\ge L'\mathcal M^{C_*'}$ and $m\le K^c$. Take $\sigma_0$ sufficiently small in the smaller range. In the larger range $\sigma/\kappa=k^{-.0001}\to0$. Thus the log cost is at most

   $$
       1+2C(\sigma/\kappa)\log(\mathrm e\kappa/\sigma)f < f/40 .
   $$

   Take $Z=(\mathcal D')^{-1}\mathcal D'$ from that corollary. It is contained in $C_{2L'}$, has log size at least $f/40$ and has the required bound on all conjugate products.

   Otherwise we claim that products of two elements of $\mathcal D\cap C_{L'-4}$ that lie in $C_{L'}$ are in $\mathcal D$. Fix such elements $x_1,x_2$. From the lifts in $C_2$ of distinct members of $\mathcal V_1$, record both conjugates of $x_1,x_2$. Each conjugate lies in $\mathcal D$ by rank invariance. A largest common class has log size at least

   $$
             \log|\mathcal V_1|-2\log|\mathcal D|\ge(.9-o(1))f .
   $$

   Dividing by a member produces this many distinct projected labels on the logarithmic scale in $\mathcal V_2$ centralizing $\beta(x_1x_2)$. As $f_*\le2f$, failure of the first centralizer test forces $x_1x_2\in\mathcal D$.

   Take $Z=\mathcal D_0^{-1}\mathcal D_0$. Its log size exceeds $f/k^5$. In the required product of conjugates, split each difference into its two factors. Conjugation by all of $A$ preserves $\ell$, including for outer actions, by the natural-module argument in [compress](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::cor::compress). This yields at most $2\mathcal M$ conjugated factors of rank at most $\sigma\rho$, each of length at most $2v+2\mathcal M$. All prefix lengths are at most $2\mathcal M(2v+2\mathcal M)<L'-4$. The closure just proved bounds the final rank by $\sigma\rho<r$.

   In either case apply [restart](#15_descent/5_step::lem::restart) to obtain the third alternative. $\blacksquare$

---

<a id="15_descent/5_step::cor::cost"></a>`cor::cost` << [def::stage](#15_descent/5_step::def::stage), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action)

**Corollary (Cost up to any stopping point).**
Start with $\ell\le\rho$ on $C_{M_{\rm in}}$. In a prefix of $b$ operations require

$$
                  M(2U)^{b+2}\le M_{\rm in}.
$$

Subject to the stated prefix conditions, at most $64/\sigma$ centralizer restrictions can occur in the stage. A stage ends on reaching $N\le r$, an available bound at most $r$, or the third operation of [operation](#15_descent/5_step::lem::operation). It then gives $\ell\le r$ on $C_M$ in the resulting group. Across the prefix, including an intermediate alphabet, the total of the decreases of $\log f$ at the main transitions, with any unfinished transition counted to its current point, is at most

$$
                  C(1+\sigma^{-1})\log k .
$$

Here $C$ is absolute and independent of $c,a$. An enlargement by the first operation increases $\log f$ by at least $\log 2$.

**Proof.**
Each of the first two operations passes the available radius with at most a factor $2U$ loss. More precisely, for any prefix read the required radius $M$ backwards, multiplying it by $2U$ at each earlier step. This gives the input in [operation](#15_descent/5_step::lem::operation) at every position. After $i\le b$ nonterminal steps the current bound $a'$ therefore holds on $C_{M(2U)^{b-i}}$. The third operation ends the stage with its own radius $M$.

The same accounting before each additional operation keeps the rank nonnegative at the identity. Each centralizer restriction deducts at least $\sigma\rho/64$ from the initial $\rho$, so there can be at most $64/\sigma$ of them. There is at most one final compression.

By [operation](#15_descent/5_step::lem::operation) the centralizer loss in $\log f$ is at most $\log(5k^2)$ and the compression loss at most $\log(2k^{10})$. Inside the compression, the full images of $Y_+$ and $\widetilde Y$ have log size at least $f/(2k^5)$ by [restart](#15_descent/5_step::lem::restart), so the same bound covers a prefix ending there. The estimates used to derive the next size require only the current inputs and, for a restart, its intermediate volume. No lower bound on the resulting $f'$ was assumed in applying [restrict](1_data.md#15_descent/1_data::lem::restrict). $\blacksquare$
