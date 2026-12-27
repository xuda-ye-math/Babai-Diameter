---
namespace: 28_small/1_window
imports:
  - 0_soluble.md
  - ../1_foundations/3_classical.md
  - ../3_support/1_subspaces.md
  - ../3_support/2_counting.md
  - ../6_diameter/3_socle.md
  - ../7_local/4_balls.md
  - ../13_moments/1_tests.md
  - ../13_moments/3_detection.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/3_records.md
---

# The initial volume and the natural dimension

In the small range the volume of every fixed power of the reduced parameter is almost the initial volume. We use the same two local estimates in the parent and in generating sets obtained by fixing successive coordinates.

---

<a id="28_small/1_window::def::parameters"></a>`def::parameters` << [25_comparison/2_windows::def::small](../25_comparison/2_windows.md#25_comparison/2_windows::def::small), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Definition (Reduced radii).**
Work in the small range $k\le K^{\alpha_0}$. Choose a fixed integer $a_*>405$ at least the exponent $c$ supplied by [local](../25_comparison/2_windows.md#25_comparison/2_windows::lem::local) for $P_s=X_0$, $a=405$, $b=1000$, $r=R_0+4$. Put

$$
      C_*=a_*+11,\qquad Q_0=X_0^{C_*}.
$$

Here $C_*$ is local to these radii. In particular $Q_0<M$, $3Q_0\le u_*$ and $Q_0=X^{o(1)}$. Consider $(T,J)$ equal to $(P,S)$ or a selected factor of a subgroup of $P$ with an arbitrary symmetric generating set $J$ containing $1$, in the latter case with $n>e^{10w}$. Require $D_J\ge DX^{-R_0-4}$ and put

$$
                 b_J=H_J(X_0^{a_*})=\log|J^{X_0^{a_*}}|.
$$

---

<a id="28_small/1_window::lem::local_count"></a>`lem::local_count` << [def::parameters](#28_small/1_window::def::parameters), [6_diameter/3_socle::def::socle](../6_diameter/3_socle.md#6_diameter/3_socle::def::socle)

**Lemma (Three counts on a reduced ball).**
One has $b_J\gg K^\mu$. For a nonempty $W\subseteq J^{X_0^2}$ the following estimates hold.

1. Always $\log|W|\ll b_J^2/K^{2\mu}$.
2. If $W$ generates a soluble group, then $\log|W|\ll b_J/K^\mu$.
3. If $W$ generates $G$ with $\log|q_G(G)|\le K$, then $\log|W|\ll b_J(\log K)^2/K^\mu$.

**Proof.**
By [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size) the groups are large and meet the order and dimension conditions of [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison). The diameter of $J$ is at least $D_J$ because its word ball of radius $s$ is in the corresponding displacement ball and the underlying vector of norm $D_J$ has orbit average zero. Thus the word ball defining $b_J$ contains a geodesic of that length, giving $b_J\gg K^\mu$. At every fixed power $X^a$, part 3 of the comparison and containment in the displacement ball give

$$
    H_J(X^a)\le\exp(k+(R_0+4+a)L)=\exp(O_a(K^{\alpha_0}))=X_0^{o(1)}.
$$

Use [large_model](../7_local/4_balls.md#7_local/4_balls::cor::large_model) with radius $X^{301}$ and accuracy $1000$, allowed since $D_J$ dominates all fixed powers. It gives $\log(2d)=O(K^{\alpha_0})$. At $X_0$ use [local](../25_comparison/2_windows.md#25_comparison/2_windows::lem::local) with the chosen parameters. Its dimension satisfies

$$
                    d_0\ll1+b_J/K^\mu\ll b_J/K^\mu,
                    \qquad d_0\le X_0^3 .
$$

These are the [models](0_soluble.md#28_small/0_soluble::def::models) on the $J$-word balls with $s=X_0^4$.

1. **General sets.** Differences of distinct members of $W$ lie in the domain of the second model. Their separation and the product rule imply a fixed positive distance between the images in operator norm. Comparing volumes of disjoint balls of a fixed small radius in real dimension $2d_0^2$ inside a ball of radius two proves the first estimate.
2. **Soluble samples.** This is [dual](0_soluble.md#28_small/0_soluble::lem::dual), valid even in $J^{X_0^4}$.
3. **Small quotients.** Put $Y=W\cup W^{-1}\cup\{1\}$. The soluble set of [tiny](0_soluble.md#28_small/0_soluble::lem::tiny) lies in $Y^{s_K}\subseteq J^{X_0^4}$ since $\log s_K=O((\log K)^2)$. Hence the log order of $q_G(G)$ is $O(b_J(\log K)^2/K^\mu)$. Within each fiber on $W$, translation on the left by the inverse of a member gives a subset of the soluble radical in $J^{X_0^4}$. The second estimate bounds its log size. Adding the two bounds proves the claim. $\blacksquare$

---

<a id="28_small/1_window::lem::large_dimension"></a>`lem::large_dimension` << [def::parameters](#28_small/1_window::def::parameters), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Lemma (Large natural dimension in the small range).**
If $k\le K^{\alpha_0}$, then $n>e^{10w}$.

**Proof.**
Assume $n\le e^{10w}$ and put $s=L_0$, $\delta_0=2^{-32}$. By [initial](../25_comparison/2_windows.md#25_comparison/2_windows::cor::initial) we have $h\gg K^{2\mu}$ and $H(X_0^a)=(1+o(1))h$ for each fixed $a$. The same estimate holds for the log sizes of the word balls between radii $1$ and $X_0^a$. In particular $b_S\sim h$.

1. **Centralizers.** For $p(x)\ge\delta_0 n$, set $Y=C_P(x)\cap B_{s^5}$, $G=\langle Y\rangle$. We claim

   $$
                           \log|Y|=o(h K^{-\theta}).
   $$

   Apply part 2 of [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers) to $Y^X$. The generators lie in $B_{X^{F+20}}$ and $X\le Q^{1/5}$. Thus $\log|q_G(Y^X)|\ll E_{\rm rec}$. When $h\le e^L$ the [cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost) is $o(K)$, so $\log|q_G(G)|\le K$ by [tiny](0_soluble.md#28_small/0_soluble::lem::tiny). Part 3 of [local_count](#28_small/1_window::lem::local_count) bounds $\log|Y|$ by $O(h(\log K)^2/K^\mu)$ since $s^5\le X_0^2$.

   When $h>e^L$ the same record costs $o(hK^{-\theta})$. In each radical fiber on $Y$, left division by one fixed member puts the translated set in $\operatorname{Rad}(G)\cap B_{2s^5}$. Apply part 2 of the local count. The claim follows since $\mu>\theta$.

2. **Increasing support.** Suppose $B_{s^2}$ contains $y\ne1$ with $p(y)\le\delta_0 n$. Use [amplify](../3_support/1_subspaces.md#3_support/1_subspaces::lem::amplify) with $B_{s^2}$ as the generating set. Its length parameter $t_0=40(2n^2+1)n^2$ satisfies $n(1+2t_0)<s$ because $\log n\le10w=o(\log s)$. We obtain $x\in B_{s^3}$ of support between $\delta_0 n$ and $2\delta_0 n$. For $g\in B_{s^3}$ the commutators $[x,g]$ lie in $B_{4s^3}$ with support at most $4\delta_0 n<2^{-16}n$. By [count](../3_support/2_counting.md#3_support/2_counting::thm::count) in the original letters their log number is at most

   $$
                        \tfrac34\log |B_{12s^3+6t_0}|+2
                            \le(\tfrac34+o(1))h .
   $$

   A fiber therefore has log size at least $h/5$. If $[x,g]=[x,g_0]$ then $g_0^{-1}g$ centralizes $x$. This violates the claim since $2s^3\le s^5$.

3. **Detection.** Thus all nonidentity elements of $B_{s^2}$ have support exceeding $\delta_0 n$. Take the model of [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows) on the parent word ball at radius $X$. Write $W=\log(2d)=O(K^{\alpha_0})$. Separation on $B_2$ implies $h\ll d^2$ by packing, so $W\to\infty$. We have $W^2=o(h)$, $W^6<s^2$, and $X^{-1000}\le e^{-100W}$.

   Use the [screen](../13_moments/1_tests.md#13_moments/1_tests::as::screen) with the original word balls and exceptional set $\{1\}$. The log volume at $W^6$ is $(1+o(1))h$ and the centralizer bound obtained above is $o(h/W)$ since $\alpha_0<\theta$. The fixed trace gap now contradicts part 2 of [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection). $\blacksquare$
