---
namespace: 15_descent/2_fibers
imports:
  - ../1_foundations/1_notation.md
  - ../7_local/3_chains.md
  - ../8_soluble/3_commuting.md
  - ../9_commuting/10_exclusion.md
  - ../14_extremum/2_budget.md
  - ../14_extremum/3_models.md
  - ../14_extremum/4_records.md
  - 1_data.md
---

# Soluble fibers at large initial volume

Here $k>\lambda^{110}$. Summing a separate absolute error for each factor would make the estimate depend on the number of factors. Instead we bound the log size of each successive fiber relative to a volume obtained by setting all earlier coordinates equal to the identity.

---

<a id="15_descent/2_fibers::lem::one_factor"></a>`lem::one_factor` << [14_extremum/2_budget::as::counterexample](../14_extremum/2_budget.md#14_extremum/2_budget::as::counterexample), [14_extremum/3_models::def::scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Soluble subsets of one projection).**
Let $T\le L\le\operatorname{Aut}T$ for a nonabelian simple group of log order at most $X$. Let $W_t$ be increasing balls with $W_1$ containing a generating set of $L$. Suppose the inner balls $C_t^*=W_t\cap T$ admit a separated model through radius $X^{405}$, of dimension $d$. For $k>\lambda^{110}$ suppose

$$
 \begin{gathered}
       b>0,\qquad \min(k,\log b)\sim k,\qquad
       \log |C^*_{\exp(k^{.359})}|\le 3b,\\
       d\le e^{2k},\qquad \log(d/b)\le 2k^{.012}.
 \end{gathered}
$$

Then any nonempty subset $\mathcal B\subseteq C^*_{4\exp(k^{.33})}$ generating a soluble subgroup satisfies $\log|\mathcal B|\le b k^{-.04}$.

**Proof.**
The model through $X^{405}$ gives the chain bound $O(k)$ on $C^*_{X^4}$ by [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain). The log index $\log[L:T]=O(K)=o(b k^{-.07})$ by [Kohl](../references.md#references::ref::Kohl) and $k>\lambda^{110}$. Hence [coordinate](../9_commuting/10_exclusion.md#9_commuting/10_exclusion::cor::coordinate) bounds the log size of every commuting set in $W_{\exp(k^{.339})}$ by $(1+o(1))b k^{-.07}$.

If $b'=\log|\mathcal B|>b k^{-.04}$ then $b'\ge k^5$ and $\log(k^4(2+d/b'))=O(k^{.012})$. Apply [commuting_sample](../8_soluble/3_commuting.md#8_soluble/3_commuting::thm::commuting_sample) with parameter $k$ and radius $s=4\exp(k^{.33})$ in $T$. Its hypotheses hold since $sX^{400}\le X^{405}$. The resulting commuting subset has word length at most $\exp(k^{.02})$ in $\mathcal B\cup\mathcal B^{-1}\cup\{1\}$ and log size at least

$$
     c'\frac{b'}{\log^2(2+d/b')}\gg b k^{-.064}.
$$

It lies in $C^*_{\exp(k^{.339})}$, contradicting the preceding estimate. $\blacksquare$

---

<a id="15_descent/2_fibers::lem::prefix"></a>`lem::prefix` << [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action), [14_extremum/3_models::def::scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales)

**Lemma (Successive projection kernels).**
In the range $k>\lambda^{110}$ suppose the volume requirements hold and

$$
                 \log|\Sigma^{\lfloor\exp(k^{.36})\rfloor}|\le 2f .
$$

Let $r=\lfloor\exp(k^{.33})\rfloor$. For a left coset of any soluble subgroup of $A$ its nonempty intersection with $\Sigma^r$ has log size $O(f k^{-.04})$.

**Proof.**
It suffices to work on the projected alphabet $\Sigma_1=\pi\Sigma$, since each fiber costs $O(E_0)=o(f k^{-.04})$ in log size by [fibers](../14_extremum/4_records.md#14_extremum/4_records::cor::fibers) and [errors](1_data.md#15_descent/1_data::lem::errors). Order the slow factors arbitrarily and put

$$
 V=\lfloor\exp(k^{.3595})\rfloor,\qquad
 H_i=\bigcap_{j<i}\ker\operatorname{pr}_j\ \text{ in }\pi A,\qquad
 b_i=\log|\operatorname{pr}_i(H_i\cap\Sigma_1^V)|.
$$

Represent each distinct $i$-th projection by one point of $H_i\cap\Sigma_1^V$. Multiply one representative per coordinate in increasing order. The first coordinate recovers the first representative, and after removing it the second recovers the next, and so on. As $m V\le\lfloor\exp(k^{.36})\rfloor$ by $\log m\le c\lambda\le k^{1/110}$, this proves

$$
                         \sum_i b_i\le 2f .
$$

At each step, fix the preceding coordinate labels in the image of the given intersection. Left divide by one member of that fiber. The resulting current coordinates form a set $Z_i\subseteq\operatorname{pr}_i(H_i\cap\Sigma_1^{2r})$. The subgroup they generate in $L_i$ is soluble. The log number of choices is at most $b_i$. Charge this directly when $b_i< f e^{-2w}/k^2$, at total cost at most $f/k^2$.

In the other coordinates, the volume lower bound in [range](1_data.md#15_descent/1_data::def::range) gives

$$
        \log b_i\ge k-k^{.0095}-2w-2\log k=k-o(k).
$$

Choose a symmetric subset of $\operatorname{pr}_i\Sigma_1$ generating $L_i$, including $1$, of size at most $5X$. This is possible by adding letters outside the current subgroup, doubling its order each time, and adjoining inverses. Form $W_t$ from this alphabet together with $\operatorname{pr}_i(H_i\cap\Sigma_1^{2r})$.

For $l=\lfloor\exp(k^{.359})\rfloor$, move the added letters to the right. Each remaining letter is conjugated by at most $l$ added letters. Lifting to $\pi A$ and using normality of $H_i$, the product of these conjugates projects from $H_i\cap\Sigma_1^V$ because $l(2r+2l)\le V$. Hence

$$
                 \log|W_l|\le b_i+l\log(5X)\le 2b_i .
$$

By [slow](../14_extremum/4_records.md#14_extremum/4_records::lem::slow), $W_{X^{405}}\cap T_i\subseteq B_{i,X^{407}}$. The model from [models](../14_extremum/3_models.md#14_extremum/3_models::lem::models) on that ball satisfies $d\le h\exp(k^{.012})\le e^{2k}$, whence $\log(d/b_i)\le k^{.012}+k^{.0095}+2w+2\log k\le2 k^{.012}$. In $Z_i$ take the largest coset of $T_i$ and left divide by one of its members. The resulting set in $W_2\cap T_i$ generates a soluble group. The loss is $O(K)$, so by [one_factor](#15_descent/2_fibers::lem::one_factor),

$$
                  \log|Z_i|\le b_i k^{-.04}+O(K)\le2b_i k^{-.04}.
$$

These bounds are uniform in the preceding labels. Multiplying the bounds on the number of choices, or adding their logarithms, proves the result. $\blacksquare$
