---
namespace: 23_soluble/3_exclusion
imports:
  - 1_activity.md
  - 2_return.md
  - ../1_foundations/1_notation.md
  - ../6_diameter/1_record.md
  - ../7_local/2_trace.md
  - ../19_caps/1_windows.md
  - ../22_return/5_layers.md
---

# Excluding soluble samples at two scales

---

<a id="23_soluble/3_exclusion::thm::starter"></a>`thm::starter` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [19_caps/1_windows::def::windows](../19_caps/1_windows.md#19_caps/1_windows::def::windows)

**Theorem (Exclusion at the intermediate scale).**
Let $K\to\infty$, $M=e(.53)$ and let $T$ be finite with trivial soluble radical. Take increasing balls $V_r$ such that $V_1$ generates $T$ and

$$
          \tfrac12 K^{.472}\le\log F=O(K^{.525}),\qquad
          h(V_{e(.47)})\le2F,\qquad h(V_{M^{500}})\le M .
$$

On $V_{M^{4C_{\rm soc}+1700}}$, with $C_{\rm soc}$ from [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small), assume a local unitary model of dimension at most $F e(.09)$, operator error at most $M^{-1000}$ and fixed trace gap $\gamma_0>0$. Then every nonempty $Y\subseteq V_1$ generating a soluble group of derived length $o(\log M)$ satisfies

$$
                        h(Y)< F/K^{.12}.
$$

**Proof.**
If the bound fails along a subsequence, reduce $\gamma_0$ to at most $1/10$ and apply [starter](1_activity.md#23_soluble/1_activity::prop::starter). Use $f=F$ and $P=M$ in [long](../22_return/5_layers.md#22_return/5_layers::def::long), keeping the original model there. Its dimension is $M^{o(1)}$ and the log ratio is $O(K^{.09})=o(\log F)$. The conjugations by $V_1$ have radius increment at most two and generate $\operatorname{Inn}T$. This contradicts [empty](2_return.md#23_soluble/2_return::thm::empty). $\blacksquare$

---

<a id="23_soluble/3_exclusion::lem::ordinary"></a>`lem::ordinary` << [23_soluble/1_activity::as::ordinary](1_activity.md#23_soluble/1_activity::as::ordinary)

**Lemma (Exclusion on one effective block).**
Assume the ordinary hypotheses, with the long model and all its estimates available on $V_{X^{4C_{\rm soc}+1700}}$. Suppose $T$ has trivial soluble radical and a symmetric set of automorphisms containing $1$ acts with radius increment at most two and generates a subgroup containing $\operatorname{Inn}T$. Then every nonempty $Y\subseteq V_1$ generating a soluble subgroup satisfies $h(Y)<F/K^{.12}$.

**Proof.**
For a violation, [ordinary](1_activity.md#23_soluble/1_activity::prop::ordinary) gives a short model with centralizer activity. Take $P=X$ and $f=F$ in [long](../22_return/5_layers.md#22_return/5_layers::def::long) and use the long model there. Indeed $h(V_{X^{500}})\le\log |T|\le X$, and $\log(2+d_+/F)\le K^{.506}=o(\log F)$. This contradicts [empty](2_return.md#23_soluble/2_return::thm::empty). $\blacksquare$
