---
namespace: 32_coordinate/2_cosets
imports:
  - 1_windows.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/3_records.md
  - ../25_comparison/4_restriction.md
  - ../30_exclusion/1_data.md
  - ../30_exclusion/8_windows.md
  - ../31_models/1_data.md
---

# Soluble cosets before projection

We first count a sample whose size is measured relative to the whole set of labels. The estimate will also be used on a shorter list of letters after changing the generating set. Its slow factors must then be chosen again.

---

<a id="32_coordinate/2_cosets::lem::prefix"></a>`lem::prefix` << [32_coordinate/1_windows::def::ranges](1_windows.md#32_coordinate/1_windows::def::ranges), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost), [30_exclusion/1_data::as::environment](../30_exclusion/1_data.md#30_exclusion/1_data::as::environment), [31_models/1_data::as::entry](../31_models/1_data.md#31_models/1_data::as::entry)

**Lemma (An estimate for every soluble coset).**
If $\log|\Sigma^E|\le2f$, then for every soluble subgroup $H\le A$ and $g\in A$,

$$
                    \log|\Sigma^r\cap gH|\le O(f K^{-3t})
$$

whenever the intersection is nonempty.

**Proof.**

1. **Prefix kernels.** Order the coordinates of $\pi A$ arbitrarily and let $N_i$ be the kernel in $\pi A$ of projection to the first $i-1$. For $s\ge1$ put

   $$
      R_i(s)=\operatorname{pr}_i\big(N_i\cap\pi(\Sigma)^s\big),
                  \qquad b_i=\log|R_i(V)|.
   $$

   For each $i$ choose a lift in the intersection for each value of $R_i(V)$. Products of these lifts in increasing order distinguish all choices by their first differing coordinate. There are at most $e^w$ coordinates by [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size), or just one in the parent case. By [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes) the products lie in $\pi(\Sigma)^E$. Hence $\sum b_i\le2f$.

2. **One effective coordinate.** Omit $b_i<f e^{-2w}/k^2$ for now. At any remaining coordinate use [entry](../31_models/1_data.md#31_models/1_data::as::entry). We have

   $$
       \log b_i\ge k-4L_--2w-2\log k
                 \ge(1-o(1))K^{.5+100t}.
   $$

   Choose at most $5X$ elements of $\Omega$ generating $L_{\rm ext}$, including inverses and $1$, by successive doublings of the generated group. This is possible since $\log|L_{\rm ext}|\le X$. Adjoin $R_i(2r)$ to these elements to make an alphabet $W_1$, and take its word balls $W_j$. Moving the chosen auxiliary elements to the right in a product from $W_l$ leaves a product from $R_i(l(2r+2l))$. Indeed each auxiliary prefix lifts to $\pi(\Sigma)^l$, and conjugation preserves $N_i$. Since $l(2r+2l)\le V$ and $K^{a+11t}=o(k)$,

   $$
              \log|W_l|\le b_i+l\log(5X)\le 2b_i .
   $$

   In [environment](../30_exclusion/1_data.md#30_exclusion/1_data::as::environment) take the chosen auxiliary generators as the generating set inside $W_1$. Fix the error exponent $D'$ there for the trace gap of [separated](../25_comparison/2_windows.md#25_comparison/2_windows::def::separated), with local parameter $X$. Since $W_1\subseteq\Omega^{2r}$, the inner ball at $X^{D'+2}$ is in $J_{\rm old}^{\lfloor X^{D'+4}\rfloor}$ by [original](../31_models/1_data.md#31_models/1_data::lem::original) and has log size at most $X$. Use [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows) there with accuracy $D'$. Its dimension satisfies

   $$
             \log(2+d/b_i)\le O(L+w+\log k)
                           \le K^{\delta+2.1t}.
   $$

   Thus [weak_exclusion](../30_exclusion/8_windows.md#30_exclusion/8_windows::cor::weak_exclusion) applies with the exponent pair $(a+4t,a+11t)$, and bounds by $b_i K^{-3t}$ the log size of any subset of $W_2\cap T$ generating a soluble subgroup.

3. **Counting the fibers.** Project the specified intersection by $\pi$. Over any fixed prefix before $i$, the values in coordinate $i$ after left division by one value form a subset of $R_i(2r)$ contained in a soluble group, the corresponding projection of $H$. Its log size is at most $b_i$ for the omitted coordinates. For the others retain a largest coset modulo $T$, at log cost $O(K)$ by [Kohl](../references.md#references::ref::Kohl). Dividing on the left again puts the values in $W_2\cap T$ and keeps them inside the soluble group. Hence the log number of choices at this coordinate is $\le b_i K^{-3t}+O(K)$.

   The total cost of the omitted coordinates is at most $f e^{-w}/k^2$. Sum the bounds over the prefixes, using the maximum fiber size at each successive coordinate. The last loss before projection is $O(E_{\rm rec})$ by [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers), or zero for the parent. Now apply [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes). $\blacksquare$

---

<a id="32_coordinate/2_cosets::cor::restrict"></a>`cor::restrict` << [32_coordinate/1_windows::def::ranges](1_windows.md#32_coordinate/1_windows::def::ranges), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/4_restriction::def::parts](../25_comparison/4_restriction.md#25_comparison/4_restriction::def::parts), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost)

**Corollary (A restriction with many labels).**
In the action case assume $\log|\Sigma^E|\le2f$. For an integer $1\le b\le r$ take a nonempty $\mathcal B\subseteq C_b$ with one lift to $Y^b$ for each label. If $\log|\mathcal B|\ge f K^{-2t}/2$ and $Y^{2b}\subseteq B_{X^F}$, there is a stable subgroup generated by left differences of the chosen lifts, of length at most $2b$, with new log size at least $(1-o(1))\log|\mathcal B|$ on those generators. Its image in the original labels is inner.

**Proof.**
Apply [subset](../25_comparison/4_restriction.md#25_comparison/4_restriction::lem::subset) with the coset estimate of [prefix](#32_coordinate/2_cosets::lem::prefix). Its two additional errors are negligible by [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes). $\blacksquare$
