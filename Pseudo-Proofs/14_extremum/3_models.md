---
namespace: 14_extremum/3_models
imports:
  - ../6_diameter/3_socle.md
  - ../7_local/2_trace.md
  - ../7_local/4_balls.md
  - 1_dimension.md
  - 2_budget.md
---

# Uniform models and two diameter thresholds

We distinguish fixed powers of $X$ used to test subsets from lengths passed to a new group. All diameter thresholds in the tests are measured relative to the same inverse displacement constant $D$.

---

<a id="14_extremum/3_models::def::scales"></a>`def::scales` << [14_extremum/2_budget::as::counterexample](2_budget.md#14_extremum/2_budget::as::counterexample), [6_diameter/3_socle::as::range](../6_diameter/3_socle.md#6_diameter/3_socle::as::range), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Definition (Powers for tests).**
Take $Q=X^{C_0}$ from [polynomial_sections](1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections) and choose $C_L$ to be the exponent supplied by [large_window](../7_local/4_balls.md#7_local/4_balls::lem::large_window) at accuracy exponent $1000$. This same exponent works in both [large_model](../7_local/4_balls.md#7_local/4_balls::cor::large_model) and [displacement_model](../7_local/4_balls.md#7_local/4_balls::cor::displacement_model). Fix an integer

$$
 R>10(C_0+C_L+10^4),\qquad
 D_*=D X^{-R},\qquad v_*=D X^{-2R},\qquad D_1=D X^{-3R}.
$$

In [counterexample](2_budget.md#14_extremum/2_budget::as::counterexample) choose $a$ sufficiently large for [geometry](2_budget.md#14_extremum/2_budget::lem::geometry) and part 2 of [compare](2_budget.md#14_extremum/2_budget::lem::compare) at this $R$. These three radii dominate any fixed power of $X$. We call a model separated here if it has error at most $X^{-1000}$, dimension at most $X^3$, operator distance at least $10^{-5}$ from the identity and absolute normalized trace at most $1-\gamma$ on nonidentity elements, with fixed $\gamma=10^{-36}/4$.

---

<a id="14_extremum/3_models::lem::models"></a>`lem::models` << [def::scales](#14_extremum/3_models::def::scales), [14_extremum/2_budget::as::counterexample](2_budget.md#14_extremum/2_budget::as::counterexample), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Lemma (Windows on the group and on a slow factor).**
Let $T,J$ satisfy the hypotheses of [compare](2_budget.md#14_extremum/2_budget::lem::compare), with $D_J\ge D_*X^{-4}$. Use $H'$ for log sizes of its displacement balls. For every fixed $b\ge1$,

$$
         H'(X^b)\le h\exp(O_b(L_k)).
$$

Both the word and displacement balls at radius $X^b$ have separated models with

$$
        d\ll 1+h\exp(O_b(L_k))/K,\qquad \log(2d)=O_b(1+k+L_k).
$$

At $k>\lambda^{110}$ one has $d\le h\exp(k^{.012})$ and $\log(2d)=O_b(k)$. There is also a separated model on the word ball of radius $v_* X^{4000}$. On $P$ we have all these assertions with $J=S$ and also a separated model on $V_{D X^{-C_L}}$.

**Proof.**
Use part 3 of [compare](2_budget.md#14_extremum/2_budget::lem::compare) with $r=R+4$, first at $b$ and then at $b+C_L$. Use [large_window](../7_local/4_balls.md#7_local/4_balls::lem::large_window) with the actual word or displacement balls, noting that $D_J X^{-C_L}\ge v_* X^{4000}$ and that all word balls lie in the corresponding displacement balls. For $k>\lambda^{110}$, $\lambda\log\lambda=o(k^{.0101})$ uniformly, hence $L_k=(1+o(1))k^{.0101}$. The claim for $P$ uses $D_S=D$. $\blacksquare$

---

<a id="14_extremum/3_models::def::small_scale"></a>`def::small_scale` << [14_extremum/2_budget::as::counterexample](2_budget.md#14_extremum/2_budget::as::counterexample)

**Definition (The smaller parameter).**
In the range $k\le\lambda^{110}$ use

$$
        K_0=K/\lambda^{1/5},\qquad X_0=\lceil e^{K_0}\rceil,\qquad
        L_0=\lceil\exp(\lambda^{112})\rceil .
$$

In particular $\log L_0=o(K^\epsilon)$ for every fixed $\epsilon>0$. We use $X_0$ only for a word model and its packing bounds. The order parameter in all section and representation arguments remains $X$.

---

<a id="14_extremum/3_models::lem::small_models"></a>`lem::small_models` << [def::scales](#14_extremum/3_models::def::scales), [def::small_scale](#14_extremum/3_models::def::small_scale), [14_extremum/2_budget::as::counterexample](2_budget.md#14_extremum/2_budget::as::counterexample), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Lemma (Models for all large sections with small word balls).**
Suppose $k\le\lambda^{110}$. Let $T$ be a large simple section of $P$ with $\log|T|\ge\xi B$. Let $J$ be a symmetric generating set containing the identity for which

$$
                   H_J(X^b)\le H(X^{b+4})
                      \quad\text{for every fixed } b\ge1 .
$$

If $|T|=|P|$ assume that under the section isomorphism $J\subseteq V_{X^3}$.

1. For any fixed $b\ge1$ the $J$-ball of radius $X^b$ has a separated model with $\log(2d)=O_b(k+L_k)=O_b(\lambda^{110})$.
2. For each fixed $b\ge1$ there is a fixed $C_b>b$ such that the $J$-ball of radius $X_0^b$ has a local unitary model of error at most $X_0^{-1000}$ and operator distance at least $10^{-5}$ from the identity on nonidentity elements, with

   $$
                d_{\rm loc}\ll 1+ H_J(X_0^{C_b})/K_0 .
   $$

   In particular $H_J(X_0^{C_3})\gg K_0^{3/2}$.

**Proof.**

1. **Original scale.**
   By [models](#14_extremum/3_models::lem::models) applied to $S$, $\log H_J(X^b)=O_b(k+L_k)=O_b(\lambda^{110})$. On the other hand $\log|T|\ge\exp(\lambda^{111})$ by [geometry](2_budget.md#14_extremum/2_budget::lem::geometry). Thus $\Delta(T,J)$ exceeds every fixed power of $X$ eventually. Apply [large_model](../7_local/4_balls.md#7_local/4_balls::cor::large_model), using the word volume bound also at $b+C_L$.

2. **Small scale.**
   For $|T|<|P|$, minimality gives $\log D_T^+\le F(\log|T|,1)=O_a(K^2/\lambda)=o(K_0^2)$ by [weight](2_budget.md#14_extremum/2_budget::def::weight). For equal order the section map is an isomorphism from $P$, and [ratio](../7_local/4_balls.md#7_local/4_balls::lem::ratio) gives

   $$
      \log(D_T^+/D_J)\le3K+F(B,1)-F(B,h)
             \le 3K+K k=o(K_0^2).
   $$

   In both cases the log ratio is at most $K_0^2$ for sufficiently large $X$, so the ratio constant can be fixed at one, independently of $a,c$. Apply [small_environment](../7_local/4_balls.md#7_local/4_balls::cor::small_environment) with this common constant. This argument requires no lower diameter threshold at the section other than the one supplied by its word ball sizes. $\blacksquare$

---

<a id="14_extremum/3_models::cor::initial"></a>`cor::initial` << [14_extremum/2_budget::as::counterexample](2_budget.md#14_extremum/2_budget::as::counterexample), [def::small_scale](#14_extremum/3_models::def::small_scale), [def::scales](#14_extremum/3_models::def::scales)

**Corollary (Initial volume).**
In both ranges $k>1.9\lambda$ eventually.

**Proof.**
Otherwise $h\le K^{1.9}$ along a subsequence. Apply [small_models](#14_extremum/3_models::lem::small_models) to $P,S$. Since $K_0/K=\lambda^{-1/5}$ and now $L_k=O(\lambda\log\lambda)$, part 3 of [compare](2_budget.md#14_extremum/2_budget::lem::compare) gives

$$
      H_S(X_0^{C_3})\le H(X_0^{C_3})\le h\exp(O(\lambda^{4/5}\log\lambda))
                                   = h K^{o(1)}.
$$

The volume lower bound implies $h\to\infty$. The images of distinct elements of $S$ in the small model are separated in operator norm by at least $10^{-5}/2$, using the error at their differences. Packing a ball in real dimension $2d_{\rm loc}^2$ gives

$$
       \sqrt h\ll d_{\rm loc}\ll1+h K^{-1+o(1)} .
$$

This implies $h\ge K^{2-o(1)}$, a contradiction. $\blacksquare$
