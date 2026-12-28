---
namespace: 32_progress/3_low
imports:
  - 1_transfer.md
  - 2_high.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/3_records.md
  - ../26_ranks/7_trials.md
  - ../27_compression/1_low.md
---

# Compressing and multiplying low labels

---

<a id="32_progress/3_low::lem::low"></a>`lem::low` << [32_progress/1_transfer::def::tables](1_transfer.md#32_progress/1_transfer::def::tables), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Lemma (Scarcity of low labels).**
In a passing trial with no step, put $\mathcal D=\{x\in\Sigma^{L'}:\ell(x)\le\sigma\rho\}$. Then

1. $h(\mathcal D)=o(f)$.
2. If $x_1,x_2\in\mathcal D\cap\Sigma^{L'-2}$ and $x_1x_2\in\Sigma^{L'}$, then $x_1x_2\in\mathcal D$.
3. $h(\mathcal D\cap\Sigma^{e(.482)})\le f/K^8$.

**Proof.**

1. **Compression.** The table contains the identity. We have $f\to\infty$ and $E=o(fK^{-c})$ for every fixed $c$ by [cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost). Also $U\le T$, so $h(\Sigma^U)\le2f$. Apply [low](../27_compression/1_low.md#27_compression/1_low::lem::low) to $\mathcal D$ and take one lift in $Y^{L'}$ of each member of the resulting set $\mathcal D'$. Call the set of lifts $B'$.

   Use $A=Y\cup B'\cup(B')^{-1}$ and the one-part partition of $B'$. Then $F_A=\Gamma$, so $h(q_{F_A} B')=h(\mathcal D')$. Write $Z'$ for the conjugated difference table including $Y_N$. Since $b_0 L'\le\mathcal M$, the conjugators have labels in $\Sigma^{\mathcal M}$. Kernel letters have identity label. Therefore products of $M$ members of $Z'$ have rank at most $\kappa\rho/8$ by the compression estimate, using $M(2+2b_0)L'<U$ to stay in the domain of the lifts.

   With no low step, $h(\alpha_H Z')<fK^{-20}$. By [partition](1_transfer.md#32_progress/1_transfer::lem::partition),

   $$
        h(\mathcal D)\le h(\mathcal D')+o(f)
               \le f K^{-20}+O(E)+o(f)=o(f).
   $$

2. **Multiplication.** If $x_1x_2$ were high, choose a lift $x$ of this product in $Y^{L'}$. For $y\in\Sigma$ record $(x_1^y,x_2^y)$. Both entries are in $\mathcal D$ by conjugacy invariance and the length bound. Thus the record has log size $o(f)$. In a largest fiber $C$ we have $h(C)\ge f-o(f)$. Every element of $C^{-1}C$ centralizes $x_1x_2$.

   Lift the fiber to $Y$, with one lift per label, and take all left differences of the lifts together with $Y_N$ as $A$. This gives $b_x(A)=0$ and $h(\alpha_\Gamma A)\ge h(C)$. The second inequality of [high](2_high.md#32_progress/2_high::lem::high) bounds this same log size by $o(f)$, a contradiction.
3. **The shorter interval.** Let $B'$ be a set of lifts in $Y^{e(.482)}$ of all labels in the assertion, one per label. Use the one-part construction of part 1 with this $B'$. In a product of at most $M$ conjugated differences all the contributing labels from $B'$ and their inverses are low. Conjugation preserves rank, and each conjugated difference is low by part 2, since the two conjugated letters and their product have length at most $(2+2b_0)e(.482)$ in $\Sigma$. Each additional kernel letter has label one. All intermediate products have length at most

   $$
                       M(2+2b_0)e(.482)<L'-2.
   $$

   Iterating part 2 shows the rank is at most $\sigma\rho\le\kappa\rho/8$ eventually. Thus absence of a low step and [partition](1_transfer.md#32_progress/1_transfer::lem::partition) now give the bound $fK^{-20}+O(E)\le f/K^8$ directly, with no preliminary compression. $\blacksquare$
