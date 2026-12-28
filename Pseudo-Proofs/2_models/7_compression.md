---
namespace: 2_models/7_compression
imports:
  - 1_window.md
  - 2_selection.md
  - 6_radial.md
  - ../1_foundations/1_notation.md
---

# Changing the alphabet and compressing the representation

We use each energy drop to start a new segment on a slightly larger alphabet. Prefixes of the new walk can be compared with the old geometric walk before any change of measure. This comparison is needed even when the repeated group letters themselves are the same.

---

<a id="2_models/7_compression::def::reset"></a>`def::reset` << [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth), [2_models/2_selection::def::entry](2_selection.md#2_models/2_selection::def::entry), [2_models/2_selection::def::energies](2_selection.md#2_models/2_selection::def::energies), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric)

**Definition (Changing the center and alphabet).**
At stage $0\le q<X$ suppose the entry estimates hold. Write

$$
  x=x_{I_0},\qquad F_*=F_{I_0}(b_q^-,2X^{-100})<Q^{-1000}B_q,
$$

where the inequality is the [volume](6_radial.md#2_models/6_radial::lem::volume) conclusion. Take $w_*=v_q+z_*$ at a minimizer for $F_*$. Append $x,x^{-1}$ to the current list, keeping both as new positions even if the values have occurred before, and take $x$ as the next starting term.

Use the **old** alphabet for the average

$$
 \begin{aligned}
   v_{q+1}
      &=\mathbb E_{d\sim\nu_{a_*}}U_d w_*
        =R w_* ,\\
   R&=(I+(a_*-1)(I-P_\sigma))^{-1},\qquad
         P_\sigma=\mathbb E_\sigma U_s .
 \end{aligned}
$$

The equation for the resolvent follows by the geometric sum. Denote the new geometric laws by $\nu'_a$ and the old ones by $\nu_a$.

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

For any probability law $\rho\le e^{b_{q+1}^+}\nu'_{2n}$, take the new geometric path with right increments, multiplying its probabilities by $\rho(G)/\nu'_{2n}(G)$ at the endpoint $G$. Let $k$ denote its length and $\bar G_j$ its prefix of length $j$ with all steps removed that were drawn from the two new slots. In order, move these new letters to the left, obtaining

$$
      G=\left(\prod_{j\,:\,\text{step }j+1\text{ uses a new slot}}
                       (x^{\bar G_j})^{\pm1}\right)\bar G_k .
$$

It follows that $x^G$ is a product of at most $2k+1$ terms, using each prefix conjugate or inverse at most twice. Subadditivity, Cauchy–Schwarz and Jensen's inequality give

$$
 \begin{aligned}
 L_{v_{q+1}}(x^G)^2
    &\le 2(2k+1)\sum_{j=0}^k L_{v_{q+1}}(x^{\bar G_j})^2,\\
 L_{v_{q+1}}(x^{\bar G_j})^2
    &\le\mathbb E_{d\sim\nu_{a_*}} L_{w_*}(x^{d^{-1}\bar G_j})^2 .
 \end{aligned}
$$

Here $d$ is independent. Discard $k>N_*=nX^{705}$ at cost at most $16e^{-X^{704}}$ for the original left side, using $\|v_{q+1}\|\le\|w_*\|\le2$ and the geometric tail with density $e^{b_{q+1}^+}$. In each inner average discard lengths $l>nX^{510}$ of $d$ at cost at most $16e^{-X^9}$ since $a_*=nX^{500}$.

Fix $j$ and a retained $l$. Work first **before reweighting**, keeping the event $k\ge j$. Write $\theta=1-1/(2n)$. Conditional on this event, the number of old slots in the first $j$ steps is binomial. Given this number $s\le j$, the law of $d^{-1}\bar G_j$ is $\sigma^{*(s+l)}$ by symmetry and independence. Including the probability of the event gives the bound

$$
    \theta^j\sigma^{*(s+l)}
       \le 2n\theta^{j-s-l}\nu_{2n}
       \le 2n\theta^{-l}\nu_{2n}
       \le e^{X^{511}}\nu_{2n}
$$

pointwise, using $-\log\theta\le1/n$. Mixing over $s$ and retained $l$ preserves this inequality. Restricting to $k\le N_*$ can only reduce this subprobability. Reweighting costs at most $e^{b_{q+1}^+}$, and $b_{q+1}^++X^{511}\le b_q^-$. The remaining measure can therefore be filled to a probability under $e^{b_q^-}\nu_{2n}$, adding a suitable fraction of the available mass. The retained contribution of each prefix is at most $F_*$.

Consequently

$$
 \mathbb E_\rho L_{v_{q+1}}(x^G)^2
   \le 2(2N_*+1)(N_*+1)(F_*+16e^{-X^9})+16e^{-X^{704}}
   \le Q^{410} F_* .
$$

We used $N_*\le Q^{201}$ and $F_*\ge e^{-3X}$ by [range](2_selection.md#2_models/2_selection::lem::range). Taking the maximum over $\rho$ proves the claim. $\blacksquare$

---

<a id="2_models/7_compression::lem::iteration"></a>`lem::iteration` << [def::reset](#2_models/7_compression::def::reset), [2_models/2_selection::def::entry](2_selection.md#2_models/2_selection::def::entry), [2_models/2_selection::def::energies](2_selection.md#2_models/2_selection::def::energies), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::projections](1_window.md#2_models/1_window::def::projections)

**Lemma (Existence of a separating projection).**
For sufficiently large $X$ failure of separation is impossible.

**Proof.**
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

By [prefix](#2_models/7_compression::lem::prefix), $B_{q+1}\le Q^{-3200}$. Using the unit point mass in the new alphabet gives $L_{v_{q+1}}(x)^2\le B_{q+1}$. Averaging over the enlarged alphabet now yields

$$
     d_{q+1}\le d_q+4X^{-100}+\sqrt{a_*}\,Q^{-1600}
                       \le d_q+10X^{-100}.
$$

Summing the center increments through any prefix of at most $X$ stages costs $O(X^{-98})<X^{-90}$. This proves by induction the entry estimates up to $q=X$, starting at [range](2_selection.md#2_models/2_selection::lem::range). Every step in the induction uses [volume](6_radial.md#2_models/6_radial::lem::volume) with uniform errors. But $B_X\le Q^{-590X} B_0<e^{-3X}$, contradicting the lower bound of [range](2_selection.md#2_models/2_selection::lem::range). $\blacksquare$

---

<a id="2_models/7_compression::thm::local_model"></a>`thm::local_model` << [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Theorem (A unitary model from one word ball).**
Fix an integer $C_{\rm amp}\ge1000$. For every sufficiently large integer $X$ take $Q=X^{C_{\rm amp}}$. Let $P$ be a finite group generated by $S=S^{-1}\ni1$ with $h=\log|S^{Q^{3000}}|\le X$. Suppose every nontrivial normal subgroup has trivial centralizer in $P$ and is not contained in $S^{Q^{3000}}$. Then there is a local unitary model $\pi$ on $S$ of error at most $Q^{-9}$ satisfying

$$
   d\le10^5+1+\frac{2\cdot10^5 h}{\log Q},\qquad
   \min_{|\lambda|=1}\|\pi(x)-\lambda I\|
             \ge5\cdot10^{-5}\qquad(1\ne x\in S).
$$

**Proof.**
For $P=1$ take the one-dimensional identity model. Otherwise take an initial alphabet by [covering](1_window.md#2_models/1_window::lem::covering). At the rank parameter of [failure](1_window.md#2_models/1_window::as::failure), [iteration](#2_models/7_compression::lem::iteration) gives a separating admissible projection. Apply [polar](../1_foundations/1_notation.md#1_foundations/1_notation::lem::polar) to the complexified exact representation on $S$ with $\eta=Q^{-6}$. The resulting model has error at most $4Q^{-12}\le Q^{-9}$. Compression before taking polar factors has distance greater than $10^{-4}$ from every unit scalar at each nonidentity element by [projections](1_window.md#2_models/1_window::def::projections). The loss is at most $Q^{-12}$. The dimension is less than $r$, as required. $\blacksquare$
