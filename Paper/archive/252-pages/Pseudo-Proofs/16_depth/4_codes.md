---
namespace: 16_depth/4_codes
imports:
  - ../1_foundations/1_notation.md
  - ../3_sections/1_setup.md
  - ../10_scales/1_parameters.md
  - 1_images.md
  - 2_trees.md
  - 3_records.md
---

# Disjoint Hamming balls and root values

The orbits of successive derived groups give nested partitions. We bound the derived length of the action of a point stabilizer on the finer parts inside one coarser part. We then assign points to disjoint Hamming balls of subtrees. The leaves in each ball can be varied to make the whole root fix its assigned points.

---

<a id="16_depth/4_codes::def::orbit_parameters"></a>`def::orbit_parameters` << [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Definition (Parameters for the orbit partitions).**
For integers $v\ge1$ put $c(1)=0$ and

$$
      c(v)=\left\lceil3\log_2\big((1+\log_2 v)\log_2 v\big)+9\right\rceil
                       \qquad(v\ge2).
$$

For a soluble permutation group $\Phi$ on at most $d_0$ points, with $\tau=\operatorname{dl}\Phi>0$, put

$$
    a=\lceil\sqrt{\tau}\rceil,\qquad
    t=\lceil \tau/a\rceil,\qquad
    i=3a+c(\max(2,d_0)).
$$

Distances between binary strings of equal length count coordinates in which they differ. A Hamming ball of radius $l$ consists of all strings at distance at most $l$ from its center.

---

<a id="16_depth/4_codes::lem::normalizer"></a>`lem::normalizer` << [def::orbit_parameters](#16_depth/4_codes::def::orbit_parameters), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Lemma (A point stabilizer in a normalizer).**
Let $V$ be a transitive soluble permutation group on $v\ge1$ points with $\operatorname{dl}V=l$. Suppose a soluble permutation group $B$ on the same points normalizes $V$ and has a common fixed point $y$. Then

$$
                      \operatorname{dl}B\le3\max(l-1,0)+c(v).
$$

**Proof.**
Induct on $l$ for all degrees at once. If $l=0$ then $v=1$ and $B=1$. When $l=1$, $V$ is abelian and regular. Indeed an element fixing $y$ fixes each point $uy$ by commutation with $u\in V$. Thus $|V|=v$.

An element of $B$ centralizing $V$ likewise fixes every point, so $B$ embeds by conjugation into $\operatorname{Aut}(V)$. A generating set of $V$ of size at most $\log_2 v$ exists by successive order doubling. The images of its generators determine an automorphism, and

$$
                     \log_2|B|\le(\log_2 v)^2.
$$

For nontrivial $B$, part 1 of [derived_words](../3_sections/1_setup.md#3_sections/1_setup::lem::derived_words) now gives $\operatorname{dl}B\le c(v)$, and the trivial group satisfies this too.

For $l\ge2$ let $b=\lfloor l/2\rfloor$ and partition the points into the orbits of $V^{(b)}$. Both $V$ and $B$ preserve this partition because $V^{(b)}$ is characteristic in $V$. Write $\Delta$ for the part containing $y$.

The image of $V$ on the set of parts is transitive of derived length at most $b$, since the action kills $V^{(b)}$. The image of $B$ there fixes $\Delta$ and normalizes this transitive image. On $\Delta$, the image of $B$ fixes $y$ and normalizes the transitive image of $V^{(b)}$, which has derived length at most $l-b$. By induction and monotonicity of $c$, the two images of $B$ each have derived length at most

$$
                         3(\lceil l/2\rceil-1)+c(v).
$$

Let $K$ be the common kernel of these actions of $B$, and let $V_*$ be the kernel of the action of $V$ on the set of parts. For each part $\Delta'=u\Delta$ with $u\in V$, the restriction of $x\in K$ to $\Delta'$ equals the restriction of $[x,u]$ to $\Delta'$. Indeed for $z\in\Delta'$ the point $u^{-1}z$ lies in $\Delta$, so

$$
                 [x,u]z=xux^{-1}u^{-1}z=xz.
$$

Also $[x,u]\in V$ by normalization and $[x,u]$ fixes every part setwise, since $x$ does. Hence the action of $K$ on each part lies in the image of $V_*$ on that part. The restrictions together are faithful, so $\operatorname{dl}K\le l$.

The quotient $B/K$ embeds in the product of the two images. Adding the length bound for $K$ gives

$$
       \operatorname{dl}B\le l+3(\lceil l/2\rceil-1)+c(v)
                      \le3(l-1)+c(v),
$$

where $3\lceil l/2\rceil\le2l$ for integers $l\ge2$. $\blacksquare$

---

<a id="16_depth/4_codes::lem::one_ball"></a>`lem::one_ball` << [def::orbit_parameters](#16_depth/4_codes::def::orbit_parameters), [16_depth/2_trees::def::tree](2_trees.md#16_depth/2_trees::def::tree), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Lemma (Fixing a point using a Hamming ball).**
Use the parameters $\tau,a,t,i$ of a soluble permutation group $\Phi$ as above. Let a complete commutator tree of height $i+r$, for an integer $r\ge0$, have all leaf values in $\Phi$. Label the subtrees of height $i$ by their paths $w\in\{0,1\}^r$ from the root, using $0$ for a left turn and $1$ for a right turn.

Fix a point $y$ and a center $w_0\in\{0,1\}^r$. If every leaf in the subtrees with $\operatorname{dist}(w,w_0)<t$ fixes $y$, then the whole root fixes $y$.

**Proof.**

1. **Actions on the finer parts.**
   Put $\Delta_h=\Phi^{(h)}y$ for $0\le h\le \tau$. For $1\le h\le \tau$ set $b=\max(0,h-a)$ and let $K_h$ be the kernel of the action of the setwise stabilizer of $\Delta_b$ in $\Phi$ on the $\Phi^{(h)}$-orbits inside $\Delta_b$. This action is defined by normality of the derived groups. For $h\le0$ put $K_h=\Phi$.

   For $h>0$, $K_{h-a}$ preserves $\Delta_b$ setwise. If $h-a>0$ this is one of the orbits it fixes as a set. Otherwise $\Delta_b=\Phi y$. By normality of $K_h$ in that setwise stabilizer we have

   $$
                           [K_h,K_{h-a}]\le K_h .
   $$

   The inclusion also holds for $h\le0$.

2. **The point stabilizer.**
   For each $h>0$ as above, $\Phi^{(b)}$ acts transitively on the $\Phi^{(h)}$-orbits in $\Delta_b$. This action has derived length at most $h-b\le a$ because it kills $\Phi^{(h)}$. The point stabilizer $\Phi_y$ normalizes this action and fixes the orbit containing $y$. There are at most $d_0$ orbits, and $\Phi_y$ is soluble as a subgroup of $\Phi$. By [normalizer](#16_depth/4_codes::lem::normalizer), the image of $\Phi_y$ on them has derived length at most $i$. Therefore

   $$
                        (\Phi_y)^{(i)}\le K_h\qquad(1\le h\le \tau).
   $$

3. **Propagation to the root.**
   At each prefix $w$ of length $q\le r$ give the corresponding node the index

   $$
                   h(w)=\tau-a\operatorname{dist}(w,w_0|_q),
   $$

   with $w_0|_q$ the first $q$ bits of $w_0$. At $q=r$ this is positive exactly within the ball of radius $t-1$. There the subtree value lies in $(\Phi_y)^{(i)}$ by the leaf hypothesis and the definition of the derived series. Elsewhere it lies in $\Phi$. Thus each node of depth $r$ has value in $K_{h(w)}$.

   A node of index $h$ above depth $r$ has two children of indices $h,h-a$ in some order. By step 1 and induction towards the root its value lies in $K_h$. The root belongs to $K_{\tau}$ and hence fixes $y$, since $\Phi^{(\tau)}=1$ has singleton orbits. $\blacksquare$

---

<a id="16_depth/4_codes::lem::root_count"></a>`lem::root_count` << [16_depth/1_images::as::table](1_images.md#16_depth/1_images::as::table), [16_depth/1_images::def::graph](1_images.md#16_depth/1_images::def::graph), [16_depth/2_trees::def::tree](2_trees.md#16_depth/2_trees::def::tree), [16_depth/3_records::def::records](3_records.md#16_depth/3_records::def::records), [def::orbit_parameters](#16_depth/4_codes::def::orbit_parameters), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Lemma (Counting root values).**
At a sufficiently large index let a nonempty $E\subseteq\mathcal B$ permit extension of records. Use the orbit parameters of $\Phi=\Phi_E$ on the blocks with $\tau=\operatorname{dl}\Phi>0$. Suppose that integers $r$ and $n_1\ge1$ satisfy

$$
\begin{gathered}
      r\ge10^5(i+t),\qquad J=i+r\le W,\qquad
      4^J+n_1\le n_*,\\
      2^{r/8}\zeta(4^J+n_1)\le\alpha/2.
\end{gathered}
$$

If $\tau>J$, then

$$
                  h(\Sigma^{s_J})\ge(\alpha/2)\,2^{r/2}n_1 .
$$

**Proof.**

1. **Disjoint balls.**
   By [trajectory](3_records.md#16_depth/3_records::lem::trajectory) take the tree, the initial pair of records at each leaf and the set $\mathcal Z$ of root values. Use the binary labels for its subtrees of height $i$ as in [one_ball](#16_depth/4_codes::lem::one_ball). A Hamming ball of radius $2t$ contains at most

   $$
            \sum_{l=0}^{2t}\binom rl
               \le64^{2t}(1+1/64)^r\le2^{r/16}
   $$

   strings. The first inequality follows by expanding the binomial power and using $64^{2t-l}\ge1$ for $l\le2t$, and the last uses $12t\le12r/10^5$ and $\log_2(1+1/64)\le1/(64\log2)$. Choose a center among the remaining strings and delete all strings within distance $2t$ until none remain. There are at least $2^r/2^{r/16}\ge2^{r/2}$ centers. Their balls of radius $t-1$ are disjoint. Each ball of radius $t-1$ involves at most

   $$
                          2^{i+r/16}\le2^{r/8}
   $$

   leaves, counting every leaf of every subtree it contains.

2. **Choosing points.**
   Assign $n_1$ points successively to each of the disjoint balls, one point per step. We maintain realizable records at every leaf by appending entries to the original records. At any stage let $\mathcal Z'$ be the set of all values in $\mathcal Z$ fixing every point assigned so far. Initially $\mathcal Z'=\mathcal Z\ne\varnothing$.

   Suppose $\mathcal Z'$ is nonempty. At this step consider only leaves in the current ball. At each such leaf, the two records have length at most $4^J+n_1$, since a leaf belongs to at most one of the balls. By extension of records<sup>[records](3_records.md#16_depth/3_records::def::records)</sup> and the union bound, outside a set of mass at most $2^{r/8}\zeta(4^J+n_1)\le\alpha/2$, each of these pairs can receive a common new image of the given point. Different leaves can use different images.

   Every $u\in\mathcal Z'$ moves mass at least $\alpha$ by [trajectory](3_records.md#16_depth/3_records::lem::trajectory). Thus on the allowed points the integral with respect to $\nu$ of the fraction of $\mathcal Z'$ moving the point is at least $\alpha/2$, by averaging over $\mathcal Z'$. Choose an allowed point $y$ moved by at least that fraction. Assign it to the current ball and append a common image of $y$ to each pair of records there. The number of remaining root values is at most $(1-\alpha/2)|\mathcal Z'|$.

3. **Simultaneous realization.**
   The updated set of root values is nonempty. Indeed, choose one realization for each current record, including records in all the earlier balls. All leaf values remain in $\Phi$ and the resulting root belongs to $\mathcal Z$, because all original entries are retained and the choices at different leaves are independent. For any assigned point, each leaf in its ball fixes it by the common image equality in that pair of records. Apply [one_ball](#16_depth/4_codes::lem::one_ball) separately to each point using its own center. This same root fixes all assigned points.

   This proves nonemptiness at every step. The set $\mathcal Z'$ used for averaging only requires the fixed points, so the existence of one such realization after each extension suffices. There are at least $2^{r/2}n_1$ steps. Consequently

   $$
       1\le|\mathcal Z|(1-\alpha/2)^{2^{r/2}n_1},\qquad
       h(\Sigma^{s_J})\ge h(\mathcal Z)\ge(\alpha/2)2^{r/2}n_1,
   $$

   by the upper bound in [trajectory](3_records.md#16_depth/3_records::lem::trajectory) and $-\log(1-u)\ge u$ for $0\le u<1$. $\blacksquare$
