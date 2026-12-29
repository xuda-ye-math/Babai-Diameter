---
namespace: 32_progress/1_transfer
imports:
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/3_records.md
  - ../25_comparison/5_perfect.md
  - ../25_comparison/6_chains.md
  - ../25_comparison/8_tower.md
  - ../29_support/1_classes.md
  - ../30_models/9_cosets.md
---

# Partitions and restrictions

Only the kernel generators are compulsory at a restriction. Keeping them inside the new generating set preserves the action used to test the step.

---

<a id="32_progress/1_transfer::def::tables"></a>`def::tables` << [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing)

**Definition (Tables of differences).**
Work at a passing table in the range $\log n>20a$, with $Y=Y(r)$ generating $\Gamma$, $Y_N$ the kernel generators, $\Sigma=\alpha_\Gamma Y$ and $f=h(\Sigma)$. Use $E=K^3+Kh e^{-L}$ and set $b_0=\lceil K^9\rceil$. For

$$
        Y_N\subseteq A=A^{-1}\subseteq Y^{L'},\qquad
              \varnothing\ne B'\subseteq A,
$$

partition $B'$ into nonempty parts $\mathcal P$. Define

$$
 \partial\mathcal P=\bigcup_{C\in\mathcal P} C^{-1}C,\qquad
 Z'=(\partial\mathcal P)^{A^{b_0}}\cup Y_N,\qquad
 F_A=\langle A\rangle,\qquad H=\langle Z'\rangle.
$$

The superscript denotes the union of the conjugates. The set $Z'$ is symmetric, contains $1$ and satisfies $Z'\subseteq Y^{(2+2b_0)L'}\subseteq Y^U$. In particular $H\le F_A$ and $N\le H$.

---

<a id="32_progress/1_transfer::lem::partition"></a>`lem::partition` << [def::tables](#32_progress/1_transfer::def::tables), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost), [25_comparison/6_chains::def::tests](../25_comparison/6_chains.md#25_comparison/6_chains::def::tests)

**Lemma (Transferring a partition).**
With these choices,

$$
 h(q_{F_A}B')\le\log|\mathcal P|+h(\alpha_H Z')+O(E).
$$

**Proof.**
Fix $C\in\mathcal P$ and $b\in C$. Partition the elements $c\in C$ by $q_H(b^{-1}c)$, using at most $|q_H Z'|$ values. In one part the difference $z=c_1^{-1}c_2$ belongs to $\operatorname{Rad}H$, lies in $A^2$ and has $z^g\in H$ for all $g\in A^{b_0}$ by construction. By [radical](../25_comparison/6_chains.md#25_comparison/6_chains::lem::radical) we have $\beta_{F_A}(z)=1$.

Thus all elements of one part have the same conjugation action on $q_{F_A}(P_{F_A})$. Use [accounted](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::accounted) on $F_A$ with generating set $A$ to bound the number of its radical images in this part by $\exp(O(E))$. Both $A$ and $Z'$ are contained in $V_{X^{26}}$ since $U<X$. Summing over the parts and using [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers) for $H$ on $Z'$ gives

$$
 h(q_{F_A}B')\le \log|\mathcal P|+h(q_H Z')+O(E)
                   \le\log|\mathcal P|+h(\alpha_H Z')+O(E).
$$

$\blacksquare$

---

<a id="32_progress/1_transfer::lem::coset"></a>`lem::coset` << [def::tables](#32_progress/1_transfer::def::tables), [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing)

**Lemma (Old labels in a radical fiber).**
Let $J\le\Gamma$ and $\varnothing\ne C\subseteq J\cap Y^{e(.492)}$. Then

$$
                h(\alpha_\Gamma C)\le h(q_J C)+f/K^{.119}.
$$

**Proof.**
Within each fiber the labels lie in one coset of $\alpha_\Gamma(\operatorname{Rad}J)$, a soluble subgroup of $\alpha_\Gamma\Gamma$. They also belong to $\Sigma^{e(.492)}$. Use [cosets](../30_models/9_cosets.md#30_models/9_cosets::thm::cosets) on each coset and sum. $\blacksquare$

---

<a id="32_progress/1_transfer::lem::retention"></a>`lem::retention` << [def::tables](#32_progress/1_transfer::def::tables), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost)

**Lemma (Keeping the labels of a sample).**
For this assertion take any nonempty $B'\subseteq Y$, and now put $Z'=(B')^{-1}B'\cup Y_N$ and $H=\langle Z'\rangle$. Then

$$
        h(\alpha_H Z')\ge h(\alpha_\Gamma B')-f/K^{.119}-O(E).
$$

**Proof.**
Fix $b\in B'$. Left translation by $b^{-1}$ preserves the cardinality of the old label set, even if $b\notin H$. Apply [coset](#32_progress/1_transfer::lem::coset) to $b^{-1}B'\subseteq H\cap Y^2$, then [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers) to $Z'\subseteq Y^2$ with this set itself as generators. $\blacksquare$
