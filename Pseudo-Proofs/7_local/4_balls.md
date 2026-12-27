---
namespace: 7_local/4_balls
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../2_models/1_window.md
  - ../2_models/2_selection.md
  - ../2_models/3_walk.md
  - ../2_models/4_smoothing.md
  - ../2_models/5_transfer.md
  - ../2_models/6_radial.md
  - ../2_models/7_compression.md
  - ../6_diameter/1_record.md
  - ../6_diameter/5_diameter.md
  - 2_trace.md
---

# Local models from the volume of a word ball

The parameter for constructing a model may be smaller than the logarithm of the order of the group. We separate the displacement estimates from the counts of short products. The entropy estimate along random paths also admits a local form.

---

<a id="7_local/4_balls::lem::short_closure"></a>`lem::short_closure` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Generation from local volume).**
Let $(V_t)$ be increasing balls in a finite group $G$. Let $L\ge1$ be an integer and $r,t>0$.

1. If $\log|V_{Lt}|<L\log2$, then every $A\subseteq V_t$ has a subset of fewer than $L$ elements generating $\langle A\rangle$.
2. Suppose $H=\langle B\rangle$, where $B\subseteq V_r$ is symmetric and contains $1$. Let $A\subseteq H\cap V_t$. If $\log|V_{L(t+2Lr)}|<L\log2$, then the conjugates $a^g$ with $a\in A$ and $g\in B^L$ generate the normal closure of $A$ in $H$.

**Proof.**

1. **Generators.** Whenever $a_i\notin\langle a_1,\ldots,a_{i-1}\rangle$ for $1\le i\le L$, all products $a_1^{e_1}\cdots a_L^{e_L}$ with $e_i\in\{0,1\}$ are distinct. Indeed, in an equality cancel the suffix following the last difference. This expresses the element at that index as a product of earlier elements and their inverses. Thus the process of adjoining elements of $A$ outside the current subgroup must finish before $L$ choices, since all these products would belong to $V_{Lt}$.

2. **Conjugates.** Put $H_i=\langle a^g:a\in A,\ g\in B^i\rangle$. If $H_i=H_{i+1}$, conjugating $H_i$ by each element of $B$ gives a subgroup of $H_i$. Symmetry shows that $H_i$ is normal in $H$, hence is the required closure.

   Otherwise strict growth from $H_0$ through $H_L$ would give conjugates $a_i'\in H_i\setminus H_{i-1}$ of radius at most $t+2Lr$ for $1\le i\le L$. The $2^L$ products just considered would lie in $V_{L(t+2Lr)}$, a contradiction. $\blacksquare$

---

<a id="7_local/4_balls::def::word_data"></a>`def::word_data` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/2_displacement::def::inverse_gap](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::inverse_gap), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)

**Definition (Word balls and displacement data).**
For a nonabelian finite simple group $T$ let $J$ be a symmetric generating set containing $1$. Use the notation

$$
     B_t=J^{\lfloor t\rfloor},\qquad H_J(t)=\log|B_t|,
     \qquad D_J=D_0(J),\qquad D_T^+=\max_A D_0(A),
$$

where $A$ ranges over all symmetric generating sets of $T$ containing $1$. In the real regular representation on the orthogonal complement of the constants take $v$ equal to $D_J$ times a minimizing unit vector for $D_J^{-1}$. Write $U$ for this representation and $V_t$ for its displacement balls at $v$. Thus $J\subseteq V_1$, $B_t\subseteq V_t$ and $\|v\|=D_J$.

---

<a id="7_local/4_balls::as::local_scale"></a>`as::local_scale` << [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Assumption (A local volume bound).**
Use the word and displacement data. Let $M$ be an integer tending to infinity, and suppose

$$
           \log M=o(u),\qquad 0<u\le(\log M)^3,\qquad Q=e^u .
$$

Let $R\ge1$ and let $W$ be a symmetric set with $J\subseteq W\subseteq V_R$. Suppose

$$
 \begin{gathered}
     RQ^{1000}\le D_J\le e^M,\qquad
     \log R+\log(D_T^+/D_J)=O(u\log M),\\
                   h_W=\log|W^{\lceil Q^{250}\rceil}|\le M .
 \end{gathered}
$$

We place no bound of the form $\log|T|\le M$ on the order.

---

<a id="7_local/4_balls::lem::local_window"></a>`lem::local_window` << [as::local_scale](#7_local/4_balls::as::local_scale), [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (A model on a set of small local volume).**
Under the local volume assumption, for all sufficiently large $M$ there exists a local unitary model $\pi$ on $W$ of dimension $d$ and error at most $Q^{-9}$ with

$$
    d\le 10^5+1+2\cdot10^5 h_W/u,\qquad
    \min_{|\lambda|=1}\|\pi(x)-\lambda I\|
                    \ge5\cdot10^{-5}\qquad(1\ne x\in W).
$$

**Proof.**

We give the changes in the proof of [local_model](../2_models/7_compression.md#2_models/7_compression::thm::local_model). We use the estimates in that proof with $M$ in place of the ambient parameter $X$. We verify the uses of the global order bound, the domain of the model and the displacement parameters. In particular we use the arguments proving the estimates, since the group need not satisfy the order hypothesis of [window](../2_models/1_window.md#2_models/1_window::as::window).

1. **Conjugation and displacement.** Write $L=\lceil2M\rceil$ and use the balls $W^{\lfloor t\rfloor}$ for the following generation arguments. For any symmetric generating subset $J'\subseteq J$ containing $1$ and any $1\ne x\in W^{\lfloor Q^2\rfloor}$, the conjugates $x^g$ with $g\in(J')^L$ generate $T$. Indeed $L(Q^2+2L)\le Q^{250}$, and $M<L\log2$. Apply part 2 of [short_closure](#7_local/4_balls::lem::short_closure) and simplicity. In particular some such conjugate fails to commute with any specified nonidentity element, since $T$ is centerless.

   Put

   $$
            D'=RQ^{1000},\qquad D_+'=D'\frac{D_T^+}{D_J}.
   $$

   We have $D'\le D_+'$, $D'\le\|v\|\le e^M$ and $\log D_+'=O(u\log M)$. Adjoin the identity and the inverses to the preceding generating family of conjugates, obtaining $Y$. For $\|z\|\le\|v\|/4$, the definition of $D_0(Y)$ gives

   $$
    \max_{g\in(J')^L}\|(U_{x^g}-I)(v+z)\|
       \ge \frac{\|v+z\|}{D_0(Y)}
       \ge \frac{3D_J}{4D_T^+}=\frac{3D'}{4D_+'}.
   $$

   Inversion preserves the displacement norm. We will use this inequality only for the short elements constructed below.

2. **Alphabet.** Part 1 of [short_closure](#7_local/4_balls::lem::short_closure) applied to $J$ gives a generating subset of size less than $L$. Adding inverses and $1$ gives $J'$ of size at most $2L+1$.

   In the proof of [covering](../2_models/1_window.md#2_models/1_window::lem::covering) start with $C=J'$ and $j=1$. For $y\in W\setminus C^{2j}$ the disjoint sets $C^j,C^jy$ lie in $(C\cup\{y,y^{-1}\})^{j+1}$. Enlarge $C$ this way and increment $j$. Then $|C^j|\ge2^{j-1}$ at each stage. Reaching $j=L+1$ would contradict the volume hypothesis since $L+1\le Q^{250}$. At termination $\mathcal A=C$ therefore satisfies

   $$
          J'\subseteq\mathcal A\subseteq W,\qquad
          |\mathcal A|\le20M,\qquad W\subseteq\mathcal A^{4M}.
   $$

   This alphabet is symmetric, and every element $g$ satisfies $\|(U_g-I)v\|\le R|g|_{\mathcal A}$ by the cocycle identity.

3. **Witnesses.** Set $r=\max(10^5,\lceil2\cdot10^5 h_W/u\rceil)$, so $10^5\le r\le M^2$. In [projections](../2_models/1_window.md#2_models/1_window::def::projections) use $W$ as the domain in both conditions. Assume no admissible projection separates this domain. We check the construction in [witnesses](../2_models/1_window.md#2_models/1_window::lem::witnesses) with $I_0=\lceil\sqrt{u\log M}\rceil$.

   For a word of alphabet length at most $Q^2$, the commutator with every admissible projection has norm at most $Q^{-4}$, by telescoping. Form the list of projections and words from that proof. Each new word moves the earlier projections by at most $Q^{-2}$ and its own by more than $Q^{-1}$, measuring movement by $\|(U_g-I)E\|$.

   At length $L$ the first differing word in two products formed by taking or omitting entries would distinguish them. After cancellation of the common prefix, the two suffixes cost at most $2LQ^{-2}<Q^{-1}$ on that projection. These $2^L$ products all lie in $W^{\lceil Q^{250}\rceil}$ since $LQ^2\le Q^{250}$. Hence the list stops earlier.

   For each listed projection take a nonidentity element of $W$ whose compression lies within $10^{-4}$ of a unit scalar. Its alphabet length is at most $4M$. The off-diagonal estimate and the commutator estimate in [witnesses](../2_models/1_window.md#2_models/1_window::lem::witnesses) use only the bound $Q^{-4}$ above. Thus $O(\log u)$ commutations with short conjugates reduce the movement on the corresponding projection to $Q^{-3}$.

   Merging by a balanced binary tree takes at most $\lceil\log_2 L\rceil$ further steps, each increasing a movement bound $b_0$ on either input to at most $4b_0+O(Q^{-4})$. This gives movement at most $Q^{-2}$ on the whole list. For an empty list start with a nonidentity letter in $J'$.

   At every step we can ensure a nonidentity output by the conjugation argument in step 1. Indeed each step takes an input length bound $a$ to at most $4a+4L$. Even with $I_0$ further steps the resulting lengths are at most $4^{I_0}M^{O(1)}<Q^2$, since $\log M=o(u)$ and $u\le(\log M)^3$. Thus every input to the conjugation argument is eligible, by induction. The stopping rule of the list now gives movement at most $Q^{-1}$ on every admissible projection for the root $x_0$. Taking the $I_0$ further commutators gives

   $$
    \begin{gathered}
       x_{i+1}=[x_i,x_i^{h_i}],\qquad |h_i|_{\mathcal A}\le L,\\
       1\ne x_i,\qquad |x_i|_{\mathcal A}\le Q^2,\qquad
           \|(U_{x_i}-I)E\|\le2Q^{-1}\quad(E\text{ admissible}).
    \end{gathered}
   $$

   The first identity runs over $0\le i<I_0$ and the second line holds for $0\le i\le I_0$. The final bound follows by the same quadratic estimate as for each individual witness.

4. **Energy selection and smoothing.** For the [geometric](../2_models/2_selection.md#2_models/2_selection::def::geometric) walks on $\mathcal A$ take $n=Q^{200}$. The proof of [walk_bounds](../2_models/2_selection.md#2_models/2_selection::lem::walk_bounds) uses $|\mathcal A|\le20M$ and the word length bound $L$ for each $h_i$. In particular any prescribed word of length at most $L$ has endpoint probability at least $e^{-M^2}$ for the walk of parameter $2n$.

   The lower energy bound in [range](../2_models/2_selection.md#2_models/2_selection::lem::range) follows from step 1 applied to $x_i$, with $D',D_+'$ in place of $D,D_+$.

   For the upper bound, test at the zero translation. A path of length at most $n M^{12}$ gives displacement at $v$ of the conjugate at most $R(2n M^{12}+Q^2)$. The exceptional probability is at most $\exp(M^8-M^{12}/2)$ under all the laws of [energies](../2_models/2_selection.md#2_models/2_selection::def::energies), and the displacement there is at most $2e^M$. Hence the minima again lie between $(D'/(2D_+'))^2$ and $(RQ^{205})^2$, with logarithmic range $O(u\log M)$.

   The adjacent energy comparison there uses the commutator identity and right translation by $h_i$, which costs at most $e^{M^2}$. The grid and telescoping proof of [selection](../2_models/2_selection.md#2_models/2_selection::lem::selection) thus gives both successful comparisons, since $\log M=o(I_0)$ and $u\log M=o(M^5)$. The finite convex separation argument in [uniform_laws](../2_models/2_selection.md#2_models/2_selection::lem::uniform_laws) gives the same pair of laws for every center. Use the reweighted paths<sup>[paths](../2_models/3_walk.md#2_models/3_walk::def::paths)</sup> and the symmetric walk<sup>[step_law](../2_models/3_walk.md#2_models/3_walk::def::step_law)</sup> with these laws. Write $N$ for the random path length, reserving $J$ for the generating set.

   The proofs of [occupation](../2_models/3_walk.md#2_models/3_walk::lem::occupation) and [domination](../2_models/3_walk.md#2_models/3_walk::lem::domination) are estimates of densities and geometric tails. The displacement comparisons for [translated_minimum](../2_models/3_walk.md#2_models/3_walk::lem::translated_minimum) and [drift](../2_models/3_walk.md#2_models/3_walk::lem::drift) use

   $$
          \frac{RnM^{12}}{\|v\|}\le M^{12}Q^{-800},\qquad
          \frac{M^{12}RQ^{205}}{\|v\|}\le M^{12}Q^{-795}.
   $$

   This gives the translated center and drift bound. The density comparison and the two successful energy comparisons give [tails](../2_models/3_walk.md#2_models/3_walk::lem::tails) as before. For the rotated moment in [rotated_moment](../2_models/4_smoothing.md#2_models/4_smoothing::lem::rotated_moment) the walk of parameter $a$ still has first and second displacement moments at most $aR$ and $2a^2 R^2$, from its length. Consequently the operator estimates of [smoothing](../2_models/4_smoothing.md#2_models/4_smoothing::lem::smoothing) apply with the same powers of $Q$.

   For the cut in [spectral_cut](../2_models/4_smoothing.md#2_models/4_smoothing::def::spectral_cut) only the trace bound and $r\le M^2$ are needed to find a spectral gap of the stated width. With $e=M^{10}Q^{-98}$, the proof of [projection_bounds](../2_models/4_smoothing.md#2_models/4_smoothing::lem::projection_bounds) gives a projection $E$ of rank at most $r/2$ whose commutators with the letters have Hilbert–Schmidt norm at most $e$. On $W$ telescoping gives operator norm at most $4Me\le Q^{-6}$. Thus $E$ is zero or admissible in step 3.

5. **Entropy at the endpoint.** Use $f(g)$ and $b(g)$ from [angle](../2_models/5_transfer.md#2_models/5_transfer::def::angle), with $x=x_{i-1}$. The bounds in [path_angle](../2_models/5_transfer.md#2_models/5_transfer::lem::path_angle) and [trace_change](../2_models/5_transfer.md#2_models/5_transfer::lem::trace_change) use the smoothing estimates and the letter bound just verified. For either endpoint law $\tau$ they give

   $$
        \mathbb E_{\omega_\tau} b(g)^2\le Q^{-7},\qquad
        |f(sg)-f(g)|\le2e b(g)+2e^2\quad(s\in\mathcal A).
   $$

   In the proof of [endpoint](../2_models/5_transfer.md#2_models/5_transfer::lem::endpoint) restrict the sum over conditioned lengths to $k\le nM^{12}$, keeping each original weight $\mathbb P_\tau(N=k)$. At such a length the endpoint law $p_k$ is supported on $W^k\subseteq W^{\lceil Q^{250}\rceil}$. Its entropy is therefore at most $h_W\le M$. The sum of reversed edge relative entropies exceeds the forward sum by $H(p_k)-H(p_0)\le M$, by the same cancellation of marginal entropies.

   More explicitly, the forward sum at each $k$ is at most the relative entropy of the conditional path against the independent steps. On averaging over the retained lengths these nonnegative conditional entropies contribute at most $b+2M^2$ by [occupation](../2_models/3_walk.md#2_models/3_walk::lem::occupation), where $b\le M^8/2$ is the density parameter. The reversed sum contributes at most $b+2M^2+M$. In the edge comparison, the sum of the second moments of the increments under the edge laws and their product replacements is at most

   $$
     O\left(e^2 n M^{12}
                   \left(\mathbb E_{\omega_\tau} b(g)^2+e^2\right)\right).
   $$

   Indeed the increment bound uses only the starting vertex, and the full occupation measure dominates the part coming from the retained lengths in both orientations. The product terms at the two endpoints cost $O(e\sqrt r+e^2)$ since $b(g)\le2\sqrt r$. Applying the relative entropy inequality and Cauchy–Schwarz as in [endpoint](../2_models/5_transfer.md#2_models/5_transfer::lem::endpoint) bounds the retained contribution to $\mathbb E_\tau(f(g_N)-f(1))$ in absolute value by

   $$
    \begin{aligned}
       &O\left(e\sqrt r+e^2+
            \sqrt{(b+2M^2+M)nM^{12}}\,e\sqrt{Q^{-7}+e^2}\right)\\
       &\hspace{3em}=O\left(e\sqrt r+e^2+M^{20}Q^{-3/2}\right)=o(Q^{-1}).
    \end{aligned}
   $$

   The omitted probability is at most $2\exp(b+M^2-M^{12}/2)$ by the density bound and the geometric tail. Since $|f|\le r\le M^2$, its contribution is also $o(Q^{-1})$. This proves the full endpoint estimate using only the local volume bound.

6. **Volume and compression.** The projection estimate of step 3 and the endpoint bound now give [spectral_mass](../2_models/5_transfer.md#2_models/5_transfer::lem::spectral_mass). In that proof the exceptional sets and secondary terms are bounded by the tail and energy estimates of step 4. The remaining argument compares the spectral projection with the one before smoothing by the spectral cut estimate. Thus the complementary second moment has norm at most $3F/r$ and the discarded trace is $o(F)$, where $F$ is the translated energy.

   Apply the segment argument of [moments](../2_models/6_radial.md#2_models/6_radial::lem::moments) and [separated](../2_models/6_radial.md#2_models/6_radial::lem::separated). These estimates use the drift, tails and spectral bounds, with $M^{10}$ segments and $10^5\le r\le M^2$. At each scale $l=10^{16j}Q^{20}\le Q^{30}$, $j\ge0$, the argument gives at least $e^{r/2000}$ representatives of alphabet length at most $M^{10}l Q^{205}$. Their displacements at the common translated center have norms at most $100R_l$ and pairwise distances at least $10^{-3}R_l$, where $R_l=\sqrt{M^{10}l F}$ and successive radii have ratio $10^8$.

   Multiply one representative per scale in decreasing order as in [volume](../2_models/6_radial.md#2_models/6_radial::lem::volume). After cancelling a common prefix, the comparison at the first difference is changed by at most $200R_l/(10^8-1)<10^{-3}R_l$ by appending the suffixes. The products are distinct and have alphabet length $O(uM^{10}Q^{235})<Q^{250}$. Hence

   $$
        h_W\ge\left(\left\lfloor\frac{10u}{16\log10}\right\rfloor+1\right)
                    \frac r{2000}\ge10^{-5}ru .
   $$

   This contradicts the choice of $r$, since $h_W>0$. We obtain a separating admissible projection of positive rank $d<r$. The argument of [compression](../2_models/7_compression.md#2_models/7_compression::lem::compression) uses only the two off-diagonal block bounds for elements of $W$ and multiplication for triples $x,y,xy\in W$. It gives unitary polar factors with error $4Q^{-12}\le Q^{-9}$ and distance at least $10^{-4}-Q^{-12}$ from every unit scalar at nonidentity elements, as required. $\blacksquare$

---

<a id="7_local/4_balls::lem::fixed_power"></a>`lem::fixed_power` << [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Fixed powers by diagonal selection).**
Fix constants $C_0>0$ and $E>0$. For every sufficiently large fixed integer $c$, the following assertion holds for all sufficiently large integers $M$ depending on $c$. Suppose $J\subseteq W\subseteq V_R$, where $W$ is symmetric, $R\ge1$ and

$$
 \begin{gathered}
    R M^{1000c}\le D_J\le e^M,\qquad
        \log R+\log(D_T^+/D_J)\le C_0(\log M)^2,\\
                       h_c=\log|W^{M^{250c}}|\le M .
 \end{gathered}
$$

There exists a local unitary model on $W$ with error at most $M^{-E}$, dimension at most $10^5+1+2\cdot10^5 h_c/\log M$ and distance at least $5\cdot10^{-5}$ from every unit scalar on each nonidentity element.

**Proof.**

Otherwise there are arbitrarily large integers $c$ for which failures occur at unbounded $M$. Take a strictly increasing sequence of these $c$ and at each one choose a failure with $\log M\ge c^2$ and $M$ larger than at the previous choice. Set $u=c\log M$ for that failure. Along the resulting sequence $\log M=o(u)$ and $u\le(\log M)^3$. All hypotheses of [local_window](#7_local/4_balls::lem::local_window) hold with $Q=M^c$ and $h_W=h_c$. The resulting dimension bound is at least as strong as the asserted one, and $Q^{-9}\le M^{-E}$ eventually. This is a contradiction. $\blacksquare$

---

<a id="7_local/4_balls::thm::word_model"></a>`thm::word_model` << [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Theorem (Model on a prescribed word ball).**
Fix $A\ge1$, $E>0$ and $C_0>0$. There is a fixed integer $C_A>A$ depending only on these constants with the following property for all sufficiently large integers $M$. Suppose

$$
       M^{C_A}\le D_J\le e^M,\qquad
       \log(D_T^+/D_J)\le C_0(\log M)^2,\qquad H_J(M^{C_A})\le M .
$$

The word ball $B_{M^A}$ has a local unitary model of error at most $M^{-E}$, with

$$
      d\ll 1+\frac{H_J(M^{C_A})}{\log M},\qquad
      \min_{|\lambda|=1}\|\pi(x)-\lambda I\|\ge5\cdot10^{-5}
                               \quad(1\ne x\in B_{M^A}).
$$

The dimension constant is absolute. One can take $E=1000$.

**Proof.**

Use [fixed_power](#7_local/4_balls::lem::fixed_power) with $C_0+1$ and $E$, and fix an eligible integer $c$. Take $R=M^A$ and $W=B_R$. Then $W\subseteq V_R$ and $\log R=A\log M\le(\log M)^2$ for large $M$. As $W^{M^{250c}}\subseteq B_{M^{A+250c}}$, the choice $C_A=\lceil A+1000c\rceil$ supplies both the volume bound and the lower displacement bound. $\blacksquare$

---

<a id="7_local/4_balls::lem::ratio"></a>`lem::ratio` << [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement), [1_foundations/2_displacement::def::inverse_gap](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::inverse_gap)

**Lemma (Displacement ratio for short generating sets).**
Let $S$ be a symmetric generating set of $T$ containing $1$. Let $F$ be a nonincreasing real function on $[1,\log|T|]$ and suppose $S$ maximizes $D_0(A)e^{-F(\log|A|)}$ over symmetric generating sets containing $1$. Write $h=\log|S|$ and use $V_t^{S}$ for the displacement balls built from $S$ as in [word_data](#7_local/4_balls::def::word_data). If $J\subseteq V_b^{S}$ with $b\ge1$, then

$$
       D_J\ge D_0(S)/b,\qquad
       \log(D_T^+/D_J)\le F(1)-F(h)+\log b .
$$

**Proof.**

Every such generating set has size at least three since $T$ is nonabelian. The maximizing inequality gives $D_0(A)\le D_0(S)\exp(F(\log|A|)-F(h))\le D_0(S)\exp(F(1)-F(h))$. On the other hand the unit vector used for $S$ has maximum displacement at most $b/D_0(S)$ under $J$. Testing the minimum that defines $D_J^{-1}$ on this vector gives the first inequality. Taking the maximum over $A$ in the preceding upper bound and dividing proves the second. $\blacksquare$

---

<a id="7_local/4_balls::cor::small_environment"></a>`cor::small_environment` << [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Corollary (A smaller parameter for word balls).**
Assume the polynomial alternating group bound. Put

$$
        K=\log X,\qquad \lambda=\log K,\qquad K_0=K/\lambda^{1/5},
                    \qquad M=\lceil e^{K_0}\rceil .
$$

Suppose

$$
 \begin{gathered}
       \exp(\lambda^{111})\le\log|T|\le X,\qquad
           \log H_J(X^a)=O_a(\lambda^{110})
                                \quad\text{for every fixed }a\ge1,\\
                    \log(D_T^+/D_J)=O(K_0^2).
 \end{gathered}
$$

For each prescribed fixed $A\ge1$ and $E>0$ there is a fixed $C_A>A$ such that, for all sufficiently large $X$, a local unitary model on $B_{M^A}$ has error at most $M^{-E}$, distance at least $5\cdot10^{-5}$ from every unit scalar at each nonidentity element, and dimension

$$
                     d\ll1+H_J(M^{C_A})/K_0 .
$$

In particular for $A=3$ one has $H_J(M^{C_3})\gg K_0^{3/2}$. The ratio hypothesis holds if $\log D_T^+=O(K^2/\lambda)$, or in the setting of [ratio](#7_local/4_balls::lem::ratio) with $b\le X^a$ for some fixed $a$ and $F(1)-F(h)=O(K(1+\lambda^{110}))$.

**Proof.**

By [diameter](../6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) we have $\log D_J\ll K^2$, so $D_J\le e^M$. For each fixed $a$, the ball $B_{X^a}$ is proper since $H_J(X^a)<\log|T|$ eventually. Thus $\Delta(T,J)>X^a$. The other direction of the same comparison, with the original ambient bound $X$, gives

$$
                    D_J> X^{a-1}/200 .
$$

In particular $D_J\ge M^C$ for any fixed $C$ eventually, since $\log M\sim K_0=o(K)$. For any such $C$ one also has $H_J(M^C)\le H_J(X)\le \exp(O(\lambda^{110}))=o(M)$. Hence [word_model](#7_local/4_balls::thm::word_model) applies. In the first sufficient condition for the ratio use $D_J\ge1$ eventually and $K^2/\lambda=o(K_0^2)$. In the second use [ratio](#7_local/4_balls::lem::ratio) and $K(1+\lambda^{110})=o(K_0^2)$.

For the volume lower bound, use the model with $A=3$. A shortest path to a point of distance at least $M$ gives $|B_M|\ge M+1$. For distinct $x,y\in B_M$, $x^{-1}y$ belongs to $B_{M^3}$, so

$$
             \|\pi(x)-\pi(y)\|
              \ge\|I-\pi(x^{-1}y)\|-M^{-E}\ge10^{-5}.
$$

In the space of complex matrices of real dimension $2d^2$, the open operator norm balls of radius $10^{-5}/2$ about these matrices are disjoint and lie inside the ball of radius $1+10^{-5}/2$ about zero. Comparing Lebesgue volumes by dilation gives $\log M\le H_J(M)\ll d^2$. Combining $\sqrt{K_0}\ll d$ with the asserted upper bound for $d$ proves the lower bound for $H_J(M^{C_3})$. $\blacksquare$

---

<a id="7_local/4_balls::lem::large_window"></a>`lem::large_window` << [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [7_local/2_trace::def::trace_gap](2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Models in the original ambient parameter).**
Assume the polynomial alternating group bound. Let $\log|T|\le X$, with $T$ a classical simple group of sufficiently large natural dimension. Let $(A_t)$ be increasing balls in $T$ satisfying $J\subseteq A_1$ and $A_t\subseteq V_t$ for $t\ge1$. For each fixed $E\ge1000$ there is a fixed integer $B$ such that for all sufficiently large $X$ and any

$$
                         1\le R\le D_J X^{-B}
$$

there is a local unitary model $\pi$ on $A_R$ with error at most $X^{-E}$ and

$$
 \begin{gathered}
        d\ll1+\frac{\log|A_{R X^B}|}{\log X},\qquad d\le X^3,\\
        \min_{|\lambda|=1}\|\pi(x)-\lambda I\|\ge5\cdot10^{-5},
        \qquad d^{-1}|\operatorname{tr}\pi(x)|\le1-10^{-36}/4
                                      \qquad (1\ne x\in A_R).
 \end{gathered}
$$

**Proof.**

1. **Choosing the enlarged ball.** By [diameter](../6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison), $\log D_T^+\le C(\log X)^2$ for a fixed $C>0$. Put

   $$
         a=\lceil E/1000\rceil+1,\qquad
         X'=X^a,\qquad b=10^{13}a .
   $$

   In [fixed_power](#7_local/4_balls::lem::fixed_power) choose an eligible fixed $c$ with constants $C_0=2C+1$ and accuracy exponent $1000a$. Put $B=b+1000c$. Take $M=X$, $R'=RX^b$ and $W=A_{R'}$. The lower displacement requirement is $R'X^{1000c}\le D_J$, exactly our radius hypothesis. In particular $D_J\ge1$, $\log R'\le\log D_T^+$ and

   $$
         \log R'+\log(D_T^+/D_J)\le2C(\log X)^2,\qquad
                                  D_J\le D_T^+\le e^X .
   $$

   We have $J\subseteq W\subseteq V_{R'}$ and $W^{X^{250c}}\subseteq A_{RX^B}$ by the ball axioms. The logarithm of its size is at most $X$. Thus the fixed power lemma gives a model $\pi_0$ on $A_{R'}$ with the asserted scalar separation, error at most $(X')^{-1000}$ and dimension

   $$
                  d_0\ll1+\frac{\log|A_{RX^B}|}{\log X}\le1+\frac{X}{\log X}.
   $$

2. **Adding the trace gap.** We have $d_0\le X^2$ for large $X$ and $\log|T|\le X'$. Also $A_1$ generates $T$. Apply [trace_gap](2_trace.md#7_local/2_trace::thm::trace_gap) to $(A_t)$ with ambient parameter $X'$ and inner radius $R$. Its required outer radius is $R(X')^{10^{13}}=R'$. This gives a model $\sigma$ on $A_R$ of dimension $1\le p\le d_0$, error at most $10(X')^{-1000}$ and absolute trace gap $10^{-36}/2$.

   On $A_R$ take the direct sum

   $$
                      \pi=\pi_0\oplus\sigma^{\oplus\lceil d_0/p\rceil}.
   $$

   The first summand preserves the operator norm separation. The copies of $\sigma$ occupy at least half the dimension, which is at most $3d_0\le X^3$. Taking the triangle inequality for traces gives the stated absolute trace gap. The product error is bounded by the maximum of the two error bounds, hence by $10(X')^{-1000}\le X^{-E}$. Identity and inversion hold in each summand. $\blacksquare$

---

<a id="7_local/4_balls::cor::large_model"></a>`cor::large_model` << [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [7_local/2_trace::def::trace_gap](2_trace.md#7_local/2_trace::def::trace_gap)

**Corollary (Word balls in the original ambient parameter).**
Assume the polynomial alternating group bound. Let $\log|T|\le X$ and let $T$ be a classical simple group of sufficiently large natural dimension. For any prescribed fixed $E\ge1000$ there is a fixed $B$ such that, for all sufficiently large $X$, each $1\le R\le D_J X^{-B}$ has a local unitary model on $B_R$ of error at most $X^{-E}$ and dimension

$$
                d\ll1+\frac{H_J(RX^B)}{\log X},\qquad d\le X^3 .
$$

It has absolute trace gap $10^{-36}/4$ and distance at least $5\cdot10^{-5}$ from every unit scalar at every nonidentity element. In particular, for any prescribed fixed $A\ge1$, one can take $R=X^A$ if $\Delta(T,J)\ge X^{A+B+2}$.

**Proof.**

Apply [large_window](#7_local/4_balls::lem::large_window) with $A_t=B_t$. The ball axioms follow from the word metric, and $B_t\subseteq V_t$ by the generator displacement bound. If $\Delta(T,J)\ge X^{A+B+2}$ then [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) gives $D_J\ge X^{A+B+1}/200\ge X^{A+B}$ for large $X$. $\blacksquare$

---

<a id="7_local/4_balls::cor::displacement_model"></a>`cor::displacement_model` << [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [7_local/2_trace::def::trace_gap](2_trace.md#7_local/2_trace::def::trace_gap)

**Corollary (Displacement balls in the original ambient parameter).**
Assume the polynomial alternating group bound. Let $\log|T|\le X$ and let $T$ be a classical simple group of sufficiently large natural dimension. For each prescribed fixed $E\ge1000$ there is a fixed $B$ such that, for all sufficiently large $X$, every $1\le R\le D_J X^{-B}$ has a local unitary model on $V_R$ of error at most $X^{-E}$ and dimension

$$
                 d\ll1+\frac{\log|V_{RX^B}|}{\log X},\qquad d\le X^3 .
$$

It has absolute trace gap $10^{-36}/4$ and distance at least $5\cdot10^{-5}$ from every unit scalar at every nonidentity element. This applies to $R=D_J X^{-B}$ when $D_J\ge X^B$, and to $R=X^A$ for any prescribed fixed $A\ge1$ when $D_J\ge X^{A+B}$.

**Proof.**

The displacement balls are increasing and contain $J$ at radius one. Take $A_t=V_t$ in [large_window](#7_local/4_balls::lem::large_window). Both stated choices of $R$ satisfy its radius condition. $\blacksquare$
