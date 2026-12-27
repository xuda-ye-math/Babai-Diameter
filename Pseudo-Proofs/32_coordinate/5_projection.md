---
namespace: 32_coordinate/5_projection
imports:
  - 1_windows.md
  - 2_cosets.md
  - 4_restart.md
  - ../13_moments/3_detection.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/3_records.md
  - ../26_ranks/7_trials.md
  - ../27_compression/1_low.md
  - ../31_models/1_data.md
---

# Reduction to one coordinate

We first test centralizers at the scale of the full action. Failure of that test forces the exceptional set for a second test to be small in one coordinate. We will use distinct letters in the actual group whenever a subgroup is taken.

---

<a id="32_coordinate/5_projection::def::interval"></a>`def::interval` << [32_coordinate/1_windows::def::ranges](1_windows.md#32_coordinate/1_windows::def::ranges), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Definition (An interval with no restriction yet).**
In the action case take a trial with $\log|\Sigma^U|\le2f$ and suppose no step exists. In the parent case no trial or step is required. Take $z,v,q,b_0,f_*$ as in [window](1_windows.md#32_coordinate/1_windows::lem::window), which is possible by [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes). In the action case put

$$
        \mathcal D=\{x\in C_{L'}:\ell(x)\le\sigma\rho\},\qquad
        \mathcal N=\pi(\mathcal D\cap C_{2v}).
$$

For the parent put $\mathcal N=\{1\}$.

---

<a id="32_coordinate/5_projection::lem::first"></a>`lem::first` << [def::interval](#32_coordinate/5_projection::def::interval), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial)

**Lemma (The first centralizer test).**
In the action case, for every $x\in C_{L'}\setminus\mathcal D$,

$$
                \log|C_\Lambda(\pi(x))\cap\mathcal V_v|
                      \le f_* K^{-2t}.
$$

**Proof.**
Lift all members of that intersection to $C_{2v}$ and record the conjugate of $x$ by the lift. The recorded values all project to $\pi(x)$, and their lengths are at most $L'+4v\le Q^{1/5}$. By [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers) the log cost is $O(E_{\rm rec})$.

If the bound fails, take a largest class and left divide by a fixed lift in it. This gives labels in $C_{4v}$ centralizing $x$, with log size $\ge(1-o(1))f_* K^{-2t}$ by [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes). Use [restrict](2_cosets.md#32_coordinate/2_cosets::cor::restrict) with $b=4v<r$. Its generators have length at most $8v$ and old labels centralizing $x$. Since $f_*\ge(1-o(1))f$, this gives a high step by [step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), a contradiction. $\blacksquare$

---

<a id="32_coordinate/5_projection::lem::exceptions"></a>`lem::exceptions` << [def::interval](#32_coordinate/5_projection::def::interval), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Lemma (Size of the exceptional set).**
One has $\log|\mathcal N|\le f/k^5$.

**Proof.**
There is nothing to show in the parent case. Suppose the estimate fails in the action case.

1. **Many low labels.** If $\log|\mathcal D|\ge f/20$, use [low](../27_compression/1_low.md#27_compression/1_low::lem::low). Its set of left differences satisfies the hypotheses of [restart](4_restart.md#32_coordinate/4_restart::lem::restart), since taking left differences does not reduce size. This gives a step, contrary to hypothesis.

2. **Few low labels.** Otherwise take any two low labels of length at most $L'-4$ in $A_0$. For each member of $\mathcal V_1$ choose a lift in $C_2$ and record the conjugates of the two labels by this lift. These lie in $\mathcal D$, by conjugation invariance of rank and the length bound. A largest class has log size at least $(.9-o(1))f$ by [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes). After left division by one lift, all the differences centralize both labels, and their distinct projections lie in $\mathcal V_2$. If the product of the two labels has length at most $L'$, it must be low by [first](#32_coordinate/5_projection::lem::first), since $f_*\le2f$.

   Take $B=(\mathcal D\cap C_{2v})^{-1}(\mathcal D\cap C_{2v})$. It has log size greater than $f/k^5$. Expand any product of $\mathcal M$ conjugates as in [restart](4_restart.md#32_coordinate/4_restart::lem::restart) into at most $2\mathcal M$ low factors of lengths at most $2v+2\mathcal M$. Every prefix has length $\le2\mathcal M(2v+2\mathcal M)<L'-4$. By the preceding argument every prefix remains low. Since $\sigma\le\kappa/8$ eventually, [restart](4_restart.md#32_coordinate/4_restart::lem::restart) gives the contradiction again. $\blacksquare$

---

<a id="32_coordinate/5_projection::lem::projection"></a>`lem::projection` << [def::interval](#32_coordinate/5_projection::def::interval), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost), [31_models/1_data::as::entry](../31_models/1_data.md#31_models/1_data::as::entry)

**Lemma (A single coordinate).**
There is a retained coordinate $i$ such that, for $V'_b=\operatorname{pr}_i C_{2b}$,

$$
 \begin{gathered}
     \mathcal V_{v/2}\cap\ker\operatorname{pr}_i\subseteq\mathcal N,\qquad
     \log|V'_z|\ge f_*-f/k^5,\qquad
     \log|V'_v|\le(1+o(1)) f_* .
 \end{gathered}
$$

Use the corresponding $T,\Omega,L_{\rm ext}$ of [entry](../31_models/1_data.md#31_models/1_data::as::entry). The $V'_b$ form increasing balls in $T$ and $\omega(V'_b)\subseteq V'_{b+1}$ for $\omega\in\Omega$. For any fixed coordinate value in $T$, the log number of its lifts in $C_{v/2}$ is at most $f/k^5+O(E_{\rm rec})$ if the fiber is nonempty.

**Proof.**
The parent has only its own coordinate and the identity projection, giving the claims. In the action case every element in $\mathcal V_{v/2}\setminus\mathcal N$ has a high lift to $C_v$. By [first](#32_coordinate/5_projection::lem::first) its centralizer meets $\mathcal V_{2z}$ in log size $o(f_*)$. Use [exceptions](#32_coordinate/5_projection::lem::exceptions) and apply [projection](../13_moments/3_detection.md#13_moments/3_detection::lem::projection) to $\Lambda$ with the interval $z,v/2,v$. This gives $i$ and the first inclusion. Left division by a fixed member in a projection fiber of $\mathcal V_z$ puts the fiber in $\mathcal V_{2z}\cap\ker\operatorname{pr}_i$, hence in $\mathcal N$. This proves the lower bound. The upper bound uses $|V'_v|\le|\mathcal V_v|$.

Since $A_0$ is normal, conjugation by a letter representing $\omega$ gives the indicated inclusion. The ball properties follow from those of $C_{2b}$. Finally in a fiber on $C_{v/2}$ left division by one member puts all slow projections in $\mathcal V_{v/2}\cap\ker\operatorname{pr}_i$. Count the remaining labels by [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers). $\blacksquare$
