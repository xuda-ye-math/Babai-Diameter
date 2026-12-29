---
namespace: 2_models/7_compression
imports:
  - ../1_foundations/1_notation.md
  - 1_window.md
  - 2_selection.md
  - 6_radial.md
---

# Changing the alphabet and compressing the representation

We use each energy drop to start a new segment on a slightly larger alphabet. The walk comparison keeps track of the positions of newly added letters, even when their group values have appeared before. The resulting contradiction gives a projection in the regular representation and quantitative bounds for its unitary compression.

---

<a id="2_models/7_compression::def::reset"></a>`def::reset` << [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth), [2_models/2_selection::def::entry](2_selection.md#2_models/2_selection::def::entry), [2_models/2_selection::def::energies](2_selection.md#2_models/2_selection::def::energies), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric)

**Definition (Changing the center and alphabet).**
At stage $0\le q<X$ suppose the entry estimates hold. Write

$$
  x=x_{I_0},\qquad F_*=F_{I_0}(b_q^-,2X^{-100})<Q^{-1000}B_q,
$$

where the inequality is the [volume](6_radial.md#2_models/6_radial::lem::volume) conclusion. Take $w_*=v_q+z_*$ at a minimizer for $F_*$, so $\|z_*\|\le2X^{-100}$ and $A_{I_0}(b_q^-,z_*)=F_*$. Append $x,x^{-1}$ to the current list, keeping both as new positions even if the values have occurred before, and take $x$ as the next starting term.

Use the old alphabet for the average

$$
 \begin{aligned}
   v_{q+1}
      &=\mathbb E_{d\sim\nu_{a_*}}U_d w_*
        =R w_* ,\\
   R&=(I+(a_*-1)(I-P_\sigma))^{-1},\qquad
         P_\sigma=\mathbb E_\sigma U_s .
 \end{aligned}
$$

The equation for the resolvent follows by summing the geometric series in $P_\sigma$. Denote the new position law and geometric laws by $\sigma',\nu'_a$ and the old ones by $\sigma,\nu_a$.

---

<a id="2_models/7_compression::lem::prefix"></a>`lem::prefix` << [def::reset](#2_models/7_compression::def::reset), [2_models/2_selection::def::entry](2_selection.md#2_models/2_selection::def::entry), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet)

**Lemma (Retaining the energy drop).**
The appended letters have $S$-length at most $Q^{1902}$, and the new entry energy satisfies

$$
       B_{q+1}\le Q^{410}F_*<Q^{-590}B_q.
$$

**Proof.**
By [walk_bounds](2_selection.md#2_models/2_selection::lem::walk_bounds), the unit point mass is allowed in the maximum defining $F_*$ at $w_*$. Thus

$$
      L_{v_0}(x)\le \sqrt{F_*}+2\|w_*-v_q\|+2\|v_q-v_0\|<1 .
$$

This proves the length assertion by [initial](1_window.md#2_models/1_window::lem::initial). In particular the next segment is allowed by [witnesses](1_window.md#2_models/1_window::lem::witnesses).

For any probability law $\rho\le e^{b_{q+1}^+}\nu'_{2n}$, take the new geometric path with right increments, multiplying its probabilities by $\rho(g)/\nu'_{2n}(g)$ at the endpoint $g$. Let $k$ denote its length. For $j\le k$ let $\bar g_j$ be the product of the first $j$ steps with the two new slots omitted wherever drawn. On an old step this product acquires the corresponding right factor. On a new step use $\bar g_j x^{\pm1}=(x^{\bar g_j})^{\pm1}\bar g_j$. Induction gives, with factors in increasing order of $j$,

$$
      g=\left(\prod_{j\,:\,\text{step }j+1\text{ uses a new slot}}
                       (x^{\bar g_j})^{\pm1}\right)\bar g_k .
$$

Thus $x^g$ is obtained by conjugating $x^{\bar g_k}$ by the displayed product over new steps. It has at most $2k+1$ factors, using the conjugate or its inverse from each prefix index at most twice. Subadditivity, Cauchy–Schwarz and Jensen's inequality give

$$
 \begin{aligned}
 L_{v_{q+1}}(x^g)^2
    &\le 2(2k+1)\sum_{j=0}^k L_{v_{q+1}}(x^{\bar g_j})^2,\\
 L_{v_{q+1}}(x^{\bar g_j})^2
    &\le\mathbb E_{d\sim\nu_{a_*}} L_{w_*}(x^{d^{-1}\bar g_j})^2 .
 \end{aligned}
$$

Here $d$ is independent. Discard $k>N_*=nX^{705}$ at cost at most $16e^{-X^{704}}$ for the original left side, using $\|v_{q+1}\|\le\|w_*\|\le2$ and the geometric tail with density $e^{b_{q+1}^+}$. In each inner average discard lengths $l>nX^{510}$ of $d$ at cost at most $16e^{-X^9}$ since $a_*=nX^{500}$.

Fix $j$ and a retained $l$. Work first under the original new-alphabet path law, keeping the event $k\ge j$. Write $\theta=1-1/(2n)$. The event has probability $\theta^j$ and is independent of the first $j$ letters. Their number of old slots is binomial with success probability $|\mathcal A|/(|\mathcal A|+2)$. Given this number $s\le j$, the law of $d^{-1}\bar g_j$ is $\sigma^{*(s+l)}$ by symmetry and independence. Including the probability of the event gives the bound

$$
    \theta^j\sigma^{*(s+l)}
       \le 2n\theta^{j-s-l}\nu_{2n}
       \le 2n\theta^{-l}\nu_{2n}
       \le e^{X^{511}}\nu_{2n}
$$

pointwise, using $-\log\theta\le1/n$. Mixing over $s$ and retained $l$ preserves this inequality. Restricting to $k\le N_*$ can only reduce this subprobability. Reweighting costs at most $e^{b_{q+1}^+}$, and $b_{q+1}^++X^{511}\le b_q^-$. Thus the retained subprobability $\xi$ of $d^{-1}\bar g_j$ is bounded pointwise by $e^{b_q^-}\nu_{2n}$. Add a fraction of the nonnegative difference $e^{b_q^-}\nu_{2n}-\xi$ to bring the mass to one. This gives a law in $\mathcal P_{b_q^-}$ for the old alphabet, so nonnegativity and [energies](2_selection.md#2_models/2_selection::def::energies) show that

$$
          \sum_{h\in P}\xi(h)L_{w_*}(x^h)^2\le F_* .
$$

Consequently

$$
 \mathbb E_\rho L_{v_{q+1}}(x^g)^2
   \le 2(2N_*+1)(N_*+1)(F_*+16e^{-X^9})+16e^{-X^{704}}
   \le Q^{410} F_* .
$$

We used $N_*\le Q^{201}$ and $F_*\ge e^{-3X}$ by [range](2_selection.md#2_models/2_selection::lem::range). Taking the maximum over $\rho$ gives the bound on $B_{q+1}$, and [volume](6_radial.md#2_models/6_radial::lem::volume) gives the strict inequality. $\blacksquare$

---

<a id="2_models/7_compression::lem::iteration"></a>`lem::iteration` << [def::reset](#2_models/7_compression::def::reset), [2_models/2_selection::def::entry](2_selection.md#2_models/2_selection::def::entry), [2_models/2_selection::def::energies](2_selection.md#2_models/2_selection::def::energies), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::projections](1_window.md#2_models/1_window::def::projections)

**Lemma (Existence of a separating projection).**
For sufficiently large $X$, the failure assumption for the rank parameter $r=\max\{10^5,\lceil2\cdot10^5 h/u\rceil\}$ leads to a contradiction.

**Proof.**
Start with the initial alphabet and the first segment from [witnesses](1_window.md#2_models/1_window::lem::witnesses) under [failure](1_window.md#2_models/1_window::as::failure). Assume the entry estimates through stage $q<X$. They hold initially by [range](2_selection.md#2_models/2_selection::lem::range). Then [volume](6_radial.md#2_models/6_radial::lem::volume) permits the change of center and alphabet in [reset](#2_models/7_compression::def::reset).

In the old alphabet $\mathcal E(w)=2\langle w,(I-P_\sigma)w\rangle$. By the spectral theorem,

$$
      \sqrt{a_*\mathcal E(Rw)}
           \le\min\{\sqrt{a_*\mathcal E(w)},2\|w\|\},\qquad
      \|(R-I)w\|\le\sqrt{a_*\mathcal E(w)} .
$$

For the first bound use $\sqrt{2a_*t}/(1+(a_*-1)t)\le2$ on $[0,2]$ and $a_*\ge2$. The second follows from [mean_square](2_selection.md#2_models/2_selection::lem::mean_square) and Jensen's inequality. Applied to $v_q$ and $w_*-v_q$ these estimates give

$$
  \sqrt{a_* \mathcal E(v_{q+1})}\le d_q+4X^{-100},\qquad
  \|v_{q+1}-v_q\|\le d_q+2X^{-100}.
$$

By [prefix](#2_models/7_compression::lem::prefix), the new letters have the required length and $B_{q+1}\le Q^{-590}B_q\le Q^{-3200}$. The point mass at the identity is admissible for the new energy by [walk_bounds](2_selection.md#2_models/2_selection::lem::walk_bounds), so $L_{v_{q+1}}(x)^2\le B_{q+1}$. The two added slots have equal displacement, giving

$$
  d_{q+1}^2=a_*\frac{|\mathcal A|\mathcal E(v_{q+1})+2L_{v_{q+1}}(x)^2}{|\mathcal A|+2}
              \le a_* \mathcal E(v_{q+1})+a_* Q^{-3200}.
$$

Taking square roots gives

$$
     d_{q+1}\le d_q+4X^{-100}+\sqrt{a_*}\,Q^{-1600}
                       \le d_q+10X^{-100}.
$$

Thus $d_{q+1}\le(1+10(q+1))X^{-100}$. Summing the center increments through any prefix of at most $X$ stages costs at most $\sum_{j<X}(3+10j)X^{-100}=O(X^{-98})<X^{-90}$. These are the remaining entry estimates at $q+1$. The estimates in [volume](6_radial.md#2_models/6_radial::lem::volume) are uniform over such stages, so we obtain the entry estimates through $q=X$ by induction. This gives

$$
          B_X\le Q^{-590X} B_0<e^{-3X}\le F_0(b_X^+,0)=B_X
$$

by the lower bound of [range](2_selection.md#2_models/2_selection::lem::range), a contradiction. $\blacksquare$

---

<a id="2_models/7_compression::thm::local_model"></a>`thm::local_model` << [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Theorem (A unitary model from one word ball).**
Let $P\ne1$ be a finite group. The assertions are uniform in $P$ and the generating set, both of which may vary with the size parameter. Write $U$ for its left regular representation on the orthogonal complement of the constants in $\mathbb C^P$, and $H_x=\langle x^P\rangle$ for the normal closure of $x$.

1. Fix an integer $C_{\rm amp}\ge1000$. For every sufficiently large integer $X$, set $Q=X^{C_{\rm amp}}$. Suppose $S=S^{-1}\ni1$ generates $P$ and

   $$
     \begin{gathered}
          h=\log|S^{Q^{3000}}|\le X,\\
          H_x\not\subseteq S^{Q^{3000}},\qquad
          C_P(H_x)\cap S^{Q^{2000}}=\{1\}
                       \qquad(1\ne x\in S^{Q^{2000}}).
     \end{gathered}
   $$

   There is a nonzero orthogonal projection $E_0$ of rank $d$ such that

   $$
      d\le100001+\frac{2\cdot10^5 h}{\log Q},\qquad
      \max_{g\in S}\|E_0U_g-U_gE_0\|\le Q^{-6}.
   $$

   On $\operatorname{ran}E_0$ take $T_g=E_0U_gE_0|_{\operatorname{ran}E_0}$ and let $\pi(g)$ be the unitary polar factor of $T_g$. Then $\pi$ is a local unitary model on $S$ of error at most $4Q^{-12}\le Q^{-9}$ with

   $$
    \max_{g\in S}\|\pi(g)-T_g\|\le Q^{-12},\qquad
    \min_{|\lambda|=1}\|\pi(x)-\lambda I\|\ge5\cdot10^{-5}
                         \qquad(1\ne x\in S).
   $$

   In particular, for $S=A^T$ with $A=A^{-1}\ni1$ generating $P$ and $T\ge1$ integral, the domain is the full $A$-ball of radius $T$. The volume used is $\log|A^{TQ^{3000}}|$.

2. Let $A=A^{-1}\ni1$ generate $P$. For an integer $m\to\infty$ put

   $$
       h_m=\log|A^m|,\qquad X_m=\lfloor m^{1/4000000}\rfloor,
                  \qquad q_m=X_m^{1000}.
   $$

   Suppose $h_m\le X_m$ and, for every $1\ne x\in A^m$,

   $$
         H_x\not\subseteq A^m,\qquad C_P(H_x)\cap A^m=\{1\}.
   $$

   For sufficiently large $m$ all the conclusions of part 1 hold with $S=A^{q_m}$ and $Q=q_m$. In particular, the model on $A^{q_m}$ has dimension $d\ll1+h_m/\log m$, commutator bound $q_m^{-6}$ for the projection, compression error at most $q_m^{-12}$ and model error at most $q_m^{-9}$. The volume hypothesis holds eventually whenever $\log(2h_m)=o(\log m)$.

**Proof.**

1. **Obtaining and compressing the projection.** The hypotheses give [window](1_window.md#2_models/1_window::as::window). Fix an initial alphabet by [covering](1_window.md#2_models/1_window::lem::covering) and set

   $$
         r=\max\{10^5,\lceil2\cdot10^5h/\log Q\rceil\}.
   $$

   Since $h\le X$, this is at most $X^2$ for sufficiently large $X$. The contradiction in [iteration](#2_models/7_compression::lem::iteration) gives a separating admissible projection. Complexify it to $E_0$. Complexification preserves its rank and the operator norms of its commutators. By [projections](1_window.md#2_models/1_window::def::projections), $1\le d<r$, its commutators have the claimed bound, and on its range

   $$
        \|T_x-\lambda I\|>10^{-4}
                        \qquad (1\ne x\in S,\ |\lambda|=1).
   $$

   The exact representation restricted to $S$ has model error zero. Apply [polar](../1_foundations/1_notation.md#1_foundations/1_notation::lem::polar) with $\eta=Q^{-6}$. Its conclusion preserves identity and inversion, gives the product error $4Q^{-12}$ and changes each $T_g$ by at most $Q^{-12}$. Subtracting this change from $10^{-4}$ gives the asserted separation. For $S=A^T$ the identity $S^j=A^{Tj}$ for integral $j\ge1$ gives the stated radii.

2. **Choosing the integer radius.** Take $X=X_m$ and $C_{\rm amp}=1000$. Since $m^{1/4000000}\to\infty$, we have $q_m\sim m^{1/4000}$ and

   $$
     S^{q_m^{2000}}=A^{q_m^{2001}}
       \subseteq A^{q_m^{3001}}=S^{q_m^{3000}}
       \subseteq A^m,\qquad q_m^{3001}\le m^{3001/4000}<m .
   $$

   The two group conditions therefore restrict to those in part 1, and $h\le h_m\le X_m$. The dimension bound follows from $\log q_m\sim(\log m)/4000$. All the norm bounds use $q_m$ itself. Finally $\log(2h_m)=o(\log m)$ implies $h_m=o(m^{1/4000000})$, which gives $h_m\le X_m$ for large $m$. $\blacksquare$
