---
namespace: 16_depth/3_records
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../3_sections/1_setup.md
  - ../10_scales/1_parameters.md
  - ../13_charges/1_channels.md
  - 1_images.md
  - 2_trees.md
---

# Recording a single trajectory

To vary the leaves of a commutator tree we retain the images of selected points under two permutations per leaf. An entropy argument first selects a large subtable. It lets us append a common image to both records at most points, after any previous admissible choices.

---

<a id="16_depth/3_records::def::records"></a>`def::records` << [16_depth/1_images::as::table](1_images.md#16_depth/1_images::as::table), [16_depth/1_images::def::graph](1_images.md#16_depth/1_images::def::graph), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Definition (Records of block images).**
Use the permutation data of a normalized table. In this construction $n$ denotes a record length. For $g\in\Sigma^P$ and $x\in\mathcal B$ set

$$
                   F_g(x)=\sigma(g)\sigma(x)\sigma(g)^{-1}.
$$

This is $\sigma(gxg^{-1})$ by local multiplication since $2P+1\le P^{90}$. For $E\subseteq\mathcal B$, a record of length $n$ for $g$ specifies two lists $(y_1,\ldots,y_n)$ and $(z_1,\ldots,z_n)$ of blocks in $\mathscr Y$, with repetitions allowed. Its class in $E$ is

$$
            \{x\in E:F_g(x)y_l=z_l\text{ for }1\le l\le n\}.
$$

A record is realizable in $E$ if this class is nonempty. The empty record has class $E$. Write

$$
       n_*=\lfloor\beta k^{-40}\rfloor,\qquad
       \zeta(n)=40\left(\frac{(1+n)k^{11}}{\beta}+P^{-50}\right).
$$

We say that $E$ permits extension of records if the following holds. Take any $g\in\Sigma^P$, any integer $0\le n\le n_*$ and any two realizable records for $g$ in $E$, each of length at most $n$. Outside a set of points $y\in\mathscr Y$ of $\nu$-mass at most $\zeta(n)$, there is a block $z$ such that appending $y\mapsto z$ to both records leaves each realizable in $E$. The two realizations may use different elements of $E$.

For nonempty $E$ put

$$
            \Xi_E=\sigma(E^{-1}E)\subseteq T,\qquad
            \Phi_E=\langle\Xi_E^\Theta\rangle.
$$

---

<a id="16_depth/3_records::lem::selection"></a>`lem::selection` << [16_depth/1_images::as::table](1_images.md#16_depth/1_images::as::table), [16_depth/1_images::def::graph](1_images.md#16_depth/1_images::def::graph), [def::records](#16_depth/3_records::def::records), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (A subtable permitting extension of records).**
For all sufficiently large indices there is a nonempty $E\subseteq\mathcal B$ permitting extension of records and satisfying

$$
              h(E)\ge\beta-2\beta k^{-10}\log d_0-\log 2 .
$$

**Proof.**

1. **An entropy maximum.**
   In the Hilbert space of $d_0$ by $d_0$ matrices with the Hilbert–Schmidt norm<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup> write $v_x=\pi(x)/\sqrt{d_0}$ for $x\in\mathcal B$. These are unit vectors. For each nonempty $A\subseteq\mathcal B$ let

   $$
       S_*(A)=\max\left\{S\left(\sum_{x\in A}p_x v_xv_x^*\right):
                              p_x\ge0,\ \sum_{x\in A}p_x=1\right\},
   $$

   where $v_xv_x^*$ denotes the rank-one projection on the matrix space. State entropy<sup>[information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)</sup> is continuous and between $0$ and $2\log d_0$ by [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement), so the maximum is attained.

   Put $\mu=\beta k^{-10}$. Choose nonempty $E_0\subseteq\mathcal B$ maximizing $h(E_0)-\mu S_*(E_0)$. Comparing with $\mathcal B$ and with each nonempty $C\subseteq E_0$ gives

   $$
     h(E_0)\ge\beta-2\mu\log d_0,\qquad
     S_*(E_0)-S_*(C)\le\mu^{-1}\log\frac{|E_0|}{|C|}.
   $$

2. **Finding common images.**
   Let $C,C'\subseteq E_0$ be nonempty. For each use a law achieving its maximum entropy and take the corresponding states $\theta_C,\theta_{C'}$. The average of these two states comes from a law supported in $E_0$. The information $\chi$<sup>[channel](../13_charges/1_channels.md#13_charges/1_channels::def::channel)</sup> in a fair choice between the states satisfies

   $$
      \chi\le S_*(E_0)-\tfrac12\big(S_*(C)+S_*(C')\big)
         \le\frac{1}{2\mu}
               \left(\log\frac{|E_0|}{|C|}+\log\frac{|E_0|}{|C'|}\right).
   $$

   For each block $y$ let $P_y$ be its orthogonal projection. Measure the pair $(y,z)$ by the orthogonal projections $M\mapsto P_z M P_y$, which sum to the identity on the matrix space. For the unit vector $U(x)/\sqrt{d_0}$ from the permutation data<sup>[graph](1_images.md#16_depth/1_images::def::graph)</sup>, the input $y$ has law $\nu$ and the output is $z=F_1(x)y$. Indeed the only nonzero block on that input has squared Hilbert–Schmidt norm $n_y/d_0$.

   The actual vector $v_x$ is within $P^{-80}$ of this vector because the Hilbert–Schmidt norm of their unscaled difference is at most $\sqrt{d_0}$ times the operator norm. By [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement) the variation error is at most $P^{-80}$, also after taking either mixture.

   Write $F_g(C)y=\{F_g(x)y:x\in C\}$. Use the event $z\notin F_1(C)y$ and denote its two probabilities by $p_C,p_{C'}$. We have

   $$
     p_C\le P^{-80},\qquad
     p_{C'}\ge\nu\{y:F_1(C)y\cap F_1(C')y=\varnothing\}-P^{-80}.
   $$

   Applying part 2 of [binary](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::binary) gives $p_{C'}\le8\chi+4p_C$. Conjugating both permutation families by $\sigma(g)$ preserves the mass of the inputs where the two image sets are disjoint, since $\sigma(g)$ preserves $\nu$. Thus for every $g\in\Sigma^P$,

   $$
     \nu\{y:F_g(C)y\cap F_g(C')y=\varnothing\}
       \le\frac{4}{\mu}
               \left(\log\frac{|E_0|}{|C|}+\log\frac{|E_0|}{|C'|}\right)
              +5P^{-80}.
   $$

3. **Deleting small classes.**
   Start with $E_0$. For $g=1$ and each $0\le l\le n_*$ there are at most $(2d_0)^{2l}$ records of length $l$. Whenever a record in this range has current class nonempty of size less than

   $$
                        \frac{|E_0|}{2(n_*+1)(2d_0)^{2l}},
   $$

   delete the entire current class. Each such deletion eliminates the record permanently. Thus the process stops after finitely many deletions and removes at most $|E_0|/2$ elements by summing the thresholds over the records. The remaining table $E$ satisfies the size bound in the statement.

   For any $g\in\Sigma^P$, applying $\sigma(g)^{-1}$ simultaneously to the input and output lists turns its record into one for $g=1$ with exactly the same class. Thus the lower bound on every nonempty class holds for all $g$ with the same denominator. Take as $C,C'$ in step 2 the two classes in $E$ of a pair of realizable records for $g$ of lengths at most $n\le n_*$. Both classes satisfy the same estimate. For the first it is

   $$
       \log\frac{|E_0|}{|C|}\le
       \log 2+\log(n_*+1)+2n\log(2d_0)\le4(1+n)k .
   $$

   Indeed $\beta\le h(Q)<Y$ and $\log(1+Y)\le k$ eventually by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), while $d_0\le P$. Since $1/\mu=k^{10}/\beta$, step 2 bounds the exceptional mass by $32(1+n)k^{11}/\beta+5P^{-80}\le\zeta(n)$. At each remaining input choose any common image of the two classes. The elements giving this image realize the extended records. $\blacksquare$

---

<a id="16_depth/3_records::lem::trajectory"></a>`lem::trajectory` << [16_depth/1_images::as::table](1_images.md#16_depth/1_images::as::table), [16_depth/1_images::def::graph](1_images.md#16_depth/1_images::def::graph), [16_depth/2_trees::def::tree](2_trees.md#16_depth/2_trees::def::tree), [def::records](#16_depth/3_records::def::records), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Preserving a nonidentity root).**
At a sufficiently large index suppose $E\subseteq\mathcal B$ is nonempty and $\operatorname{dl}\Phi_E>J$ for an integer $1\le J\le W$. There exists a complete commutator tree of height $J$ with the following leaf data. At each leaf we specify a possibly different $g\in\Sigma^{J\omega_J}$ and two records for that $g$. Both records at a leaf are realizable in $E$ and have length at most $4^J$.

At each leaf choose realizations $x_1,x_2$ independently for the two records and label the leaf by

$$
                          F_g(x_1)^{-1}F_g(x_2).
$$

The choices may also be made independently at different leaves. Every leaf value belongs to $\Phi_E$. Let $\mathcal Z$ be the set of distinct root values from all the choices. Then

$$
        \varnothing\ne\mathcal Z\subseteq T^{s_J}\setminus\{1\},
        \qquad
        h(\mathcal Z)\le h(\Sigma^{s_J}),\qquad
        \nu\{y:uy\ne y\}\ge\alpha\quad(u\in\mathcal Z).
$$

**Proof.**
Apply [short_tree](2_trees.md#16_depth/2_trees::lem::short_tree) with $\Xi=\Xi_E$. At each leaf the initial value is a conjugate of $\sigma(x_1^{-1}x_2)$ for $x_1,x_2\in E$, by a word of length at most $J\omega_J$ in $T$. Lift this conjugating word letter by letter to a word $g$ in $\Sigma$. By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) and the word bounds<sup>[tree](2_trees.md#16_depth/2_trees::def::tree)</sup>, $J\omega_J\le s_J=P^{o(1)}<P$ uniformly for $J\le W$. Local multiplication along the word and on $x_1^{-1}x_2$ identifies the leaf value with the displayed product. For any pair $x_1,x_2\in E$ that product is in $\Phi_E$, since it equals $\sigma(g)\sigma(x_1^{-1}x_2)\sigma(g)^{-1}$.

Choose a block moved by the original root. Expand the tree into $4^J$ occurrences of leaves or their inverses and follow that block through the word from right to left. At a positive occurrence sending $u$ to $v$, put $z=F_g(x_2)u$. Record the entries

$$
                     F_g(x_2)u=z,\qquad F_g(x_1)v=z .
$$

At an inverse occurrence interchange $1$ and $2$. Collect the entries for each of the two permutations at each leaf over all occurrences of that leaf. Each record has length at most $4^J$ and has its initial realization.

Use the same new pair of realizations for every occurrence of a given leaf, including inverse occurrences. In the order of evaluation the recorded equalities force the original intermediate and final points of each occurrence whenever its input is unchanged. Induction shows that the entire trajectory stays fixed, so the modified root still moves the chosen block.

Each modified leaf is again a conjugated letter of $T$. Lift that letter by the single element $x_1^{-1}x_2\in\Sigma$ and retain the conjugating word $g$. The expansion now has $\Sigma$-length at most $(1+2J\omega_J)4^J=s_J$. Local multiplication at all its prefixes shows that the root is the image of this word under $\sigma$. Consequently $\mathcal Z\subseteq\sigma(\Sigma^{s_J})\subseteq T^{s_J}$, proving the counting bound. Since $s_J\le P^{20}$, the moved mass assertion follows from the permutation data<sup>[graph](1_images.md#16_depth/1_images::def::graph)</sup>. $\blacksquare$
