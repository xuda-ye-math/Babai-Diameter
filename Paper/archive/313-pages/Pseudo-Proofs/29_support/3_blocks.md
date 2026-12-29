---
namespace: 29_support/3_blocks
imports:
  - 1_classes.md
  - 2_models.md
  - ../1_foundations/1_notation.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/3_records.md
  - ../25_comparison/9_classes.md
---

# A second comparison of supports

---

<a id="29_support/3_blocks::def::blocks"></a>`def::blocks` << [29_support/1_classes::def::passing](1_classes.md#29_support/1_classes::def::passing), [29_support/1_classes::def::classes](1_classes.md#29_support/1_classes::def::classes), [29_support/2_models::def::active](2_models.md#29_support/2_models::def::active)

**Definition (Blocks of indistinguishable sources).**
Put $b=R^{B_{\rm sup}}$ and, in $G^\circ$, set

$$
 \mathcal A=\{x^g:x\in G^\circ\cap S_N^b,\ g\in S_N^{e(.51)}\},
 \qquad D_i=\{x\in\mathcal A:\theta_i(x)\ne1\}.
$$

Group the classes $C_i$ with equal $D_i$ into a block. Retain the blocks for the distinct nonempty inclusion-maximal $D_i$, choosing a representative index $i$ for each. Write $E_i$ for the union of its classes and $\vartheta_i$ for the action of $G^\circ$ on $E_i$. The choice of an orbit $O_i$ in a class need not be equivariant.

---

<a id="29_support/3_blocks::lem::record"></a>`lem::record` << [def::blocks](#29_support/3_blocks::def::blocks), [29_support/1_classes::def::classes](1_classes.md#29_support/1_classes::def::classes), [29_support/1_classes::def::passing](1_classes.md#29_support/1_classes::def::passing), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action)

**Lemma (The two fiber bounds).**
The block system is permuted by $\Gamma$. On $G^\circ\cap S_N^{\lfloor b/2\rfloor}$ the equality tests for $\vartheta_i$ and $\theta_i$ agree. In particular all choices of representative give the same $h(\Omega_i)$. On $\Gamma^\circ\cap Y^{\lfloor b/2\rfloor}$ any one fiber of the joint record $(\theta_i\pi)_i$ over retained blocks has at most $\exp O(K^3)$ different $\alpha_\Gamma$ labels. Conversely, a fiber of $\alpha_\Gamma$ has at most $\exp O(E)$ different joint records. These conclusions include the smaller domain of length $e(.482)$.

**Proof.**
On $\mathcal A$ triviality at the chosen orbit is equivalent to triviality on the entire class by [classes](1_classes.md#29_support/1_classes::lem::classes), since $b+2e(.51)<Q^{.15}$. The family of subsets of classes on which the elements of $\mathcal A$ act nontrivially is invariant under the class permutation group. In fact, after any further conjugation, replace the composite conjugator by a representative of its class permutation of length at most $e(.51)$, using [permutation](../25_comparison/9_classes.md#25_comparison/9_classes::lem::permutation). On whole classes this preserves the support pattern. Inclusion and equality of the $D_i$ are exactly implications and equivalences of membership across these patterns. They are therefore preserved as well.

For two words of length at most $b/2$ in the kernel, take their left difference, of length at most $b$ in the kernel. The difference belongs to $\mathcal A$. Equalities on a representative orbit thus imply equality on its whole block. This applies in particular on $S_0$. If all retained records agree, the difference acts trivially on every class by maximality. Its additional visible label $\varphi$ then determines its radical image by [classes](1_classes.md#29_support/1_classes::lem::classes), at cost $O(K^3)$. More explicitly, equal joint and visible labels imply equal radical image and hence equal selected action.

For the converse, on the $Y$ words the radical image determines every orbit record. A fiber of the selected action has log radical image $O(E)$ by [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers), since $b<Q^{1/5}$. For $P$ acting on itself the selected label already determines the element. $\blacksquare$

---

<a id="29_support/3_blocks::lem::pure"></a>`lem::pure` << [def::blocks](#29_support/3_blocks::def::blocks), [29_support/2_models::def::active](2_models.md#29_support/2_models::def::active), [29_support/1_classes::def::passing](1_classes.md#29_support/1_classes::def::passing)

**Lemma (A word supported on one block).**
For each active representative $i$ there is a word $w\in G^\circ$ of $S_N$-length at most $bK^{O(1)}$ with

$$
   \theta_i(w)\ne1,\qquad \varphi(w)=1,\qquad
            \theta_j(w)=1\quad(D_j\ne D_i).
$$

Define $M_i=C_{G^\circ}(\langle w^{G^\circ}\rangle)$. Then

$$
 \mathcal A\cap\ker\theta_i \ \subseteq\ M_i\ \subseteq\ \ker\theta_i.
$$

**Proof.**
There are two letters in $S_0$ with the same $\varphi$ and different $\theta_i$, since $f/K^{20}\gg K^4$ by [cost](1_classes.md#29_support/1_classes::lem::cost) whereas the log number of visible values is $O(K^3)$. Use their left difference and, for each $j$ with $D_j\ne D_i$, one element of $D_i\setminus D_j$ as leaves of a balanced binary tree. All leaves are nontrivial under $\theta_i$. Join two values by $[x,y^g]$ with $g\in S_0^\ell$ so that the result is nontrivial there. Such a conjugator exists by [orbit](2_models.md#29_support/2_models::lem::orbit), [source](2_models.md#29_support/2_models::lem::source) and [tests](2_models.md#29_support/2_models::lem::tests), lifting letters from $\Omega_i$.

The leaves have $S_N$-length at most $3b$. The bound changes by $s\mapsto4s+4\ell e(.51)$ at each of $O(\log(2m))$ levels, so every word used has length $bK^{O(1)}=X^{o(1)}$. By [classes](1_classes.md#29_support/1_classes::lem::classes) rewriting in $S_0$ costs no extra letters. Each operation thus takes place well within the ball for the tests. Every coordinate vanishing on a leaf vanishes at the root because these actions are homomorphisms on $G^\circ$. This proves the assertions about $w$.

The right inclusion follows upon applying $\theta_i$ and [source](2_models.md#29_support/2_models::lem::source). For the other one, take $x\in\mathcal A\cap\ker\theta_i$. In every class with $D_j=D_i$ one has $\theta_j(x)=1$. For the remaining classes and the visible action, $w$ is trivial. Hence for $g\in S_0^{\lceil2X\rceil}$ the commutator $[x^g,w]$ acts trivially in every class and at every visible source.

It has a lift of $Y$-length $X^{1+o(1)}$ and so has trivial radical image by [classes](1_classes.md#29_support/1_classes::lem::classes). Its $d_N$ displacement is $X^{1+o(1)}$, hence the commutator itself is trivial by [passing](1_classes.md#29_support/1_classes::def::passing). These conjugates of $x$ generate its normal closure by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation). Equivalently $x$ centralizes the normal closure of $w$, as required. $\blacksquare$

---

<a id="29_support/3_blocks::def::cover"></a>`def::cover` << [def::blocks](#29_support/3_blocks::def::blocks), [29_support/2_models::def::active](2_models.md#29_support/2_models::def::active), [29_support/1_classes::def::passing](1_classes.md#29_support/1_classes::def::passing)

**Definition (The group used for short words).**
For each active representative take the normal subgroup $M_i$ of [pure](#29_support/3_blocks::lem::pure) and write

$$
 \rho_i:G^\circ\longrightarrow T_i^0=G^\circ/M_i,\qquad
 \psi_i:T_i^0\longrightarrow L_i,\qquad
 \theta_i=\psi_i\rho_i,\quad S_T=\rho_i S_0 .
$$

Here and below $S_T$ pertains to the chosen $i$. We use $\psi_i$ as a map of groups and its inverse on short balls only.

---

<a id="29_support/3_blocks::lem::injective"></a>`lem::injective` << [def::cover](#29_support/3_blocks::def::cover), [def::blocks](#29_support/3_blocks::def::blocks)

**Lemma (Unique short lifts).**
The map $\psi_i$ is injective on $\rho_i(G^\circ\cap S_N^{\lfloor b/2\rfloor})$. It maps $S_T^j$ bijectively to $\Omega_i^j$ for $j\le R^{B_{\rm sup}-1}$. For any words and products in these domains of injectivity, their inverse images there agree with the corresponding operations whenever the latter stay in the domain.

**Proof.**
Use the left inclusion of [pure](#29_support/3_blocks::lem::pure) on the difference of two representatives. The second assertion follows since $2e(.51)R^{B_{\rm sup}-1}<b$, and the last follows from injectivity and multiplicativity. This does not require $M_i$ to act trivially on every class of the block. $\blacksquare$
