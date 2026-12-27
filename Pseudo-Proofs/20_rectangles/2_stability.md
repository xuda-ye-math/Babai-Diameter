---
namespace: 20_rectangles/2_stability
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/2_blocks.md
  - ../7_local/2_trace.md
  - ../7_local/3_chains.md
  - ../8_soluble/1_extraction.md
  - 1_spectral.md
---

# Matrix tests and stable subtables

Put $K=\log X$ and let $X$ tend to infinity. We use the Hilbert–Schmidt norm<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>. For matrices write $[Z,x]_{\rm add}=Zx-xZ$ to distinguish this difference from a group commutator. A table is a nonempty finite set, with labels retained if different labels give the same matrix.

---

<a id="20_rectangles/2_stability::lem::matrix_chain"></a>`lem::matrix_chain` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [20_rectangles/1_spectral::def::truncation](1_spectral.md#20_rectangles/1_spectral::def::truncation)

**Lemma (Matrix tests in a subspace).**
Consider a sequence of tables $X_i$ of unitary $d$ by $d$ matrices and contractions $Z_i$, with $d\le X^3$. Suppose $\log|X_i|\ge h\to\infty$, and for fixed $c>0$ and $\epsilon K^2=o(1)$,

$$
 \begin{aligned}
 \|[Z_i,x]_{\rm add}\|_2&\le\epsilon\sqrt d &&(x\in X_j,\ j<i),\\
 \|[Z_i,x'x^*]_{\rm add}\|_2^2&\ge cd &&(x,x'\in X_i\text{ at distinct labels}).
 \end{aligned}
$$

Suppose all ordered prefix products $x_1\cdots x_i$ with $i\le\lceil K^2\rceil$ are within $o(\sqrt d)$ of a fixed complex matrix subspace $\mathcal U$ of dimension $r$. All errors are uniform. The sequence has length $O_c(1+\log(2+r/h))$.

**Proof.**

1. **A separated test.** Work through the first $\lceil K^2\rceil$ available steps. Choose independent uniform labels. Just before step $i$ let $M$ be the prefix product, initially $I$. Regard matrices as Hilbert space vectors and write $\widehat x=x/\sqrt d$. Put

   $$
    \rho=\mathbb E_M\widehat M\widehat M^*,\qquad
    A_x=\mathbb E_M\widehat{Mx}\widehat{Mx}^*,\qquad
    B=\mathbb E_{x\in X_i} A_x ,
   $$

   where the products of vectors with their adjoints denote outer products. Right multiplication by $x$ is unitary, so $A_x$ has the spectrum of $\rho$. The contraction $D_x:T\mapsto[Z_i,Tx^*]_{\rm add}/2$ gives a positive contraction $F_x=D_x^*D_x$. Telescoping through the prefix gives $\|[Z_i,M]_{\rm add}\|_2\le \lceil K^2\rceil\epsilon\sqrt d$. Thus

   $$
     \operatorname{tr}(F_x A_x)=o(1),\qquad
     \operatorname{tr}(F_x A_{x'})\ge c/4-o(1)\quad(x'\ne x).
   $$

   Replacing $F_x$ by $F'_x=P_{\mathcal U}F_xP_{\mathcal U}$ changes both traces by $o(1)$ since each normalized vector changes by $o(1)$ on projection. This contraction has rank at most $r$.

2. **Two labels with close projections.** Choose a small fixed $\zeta>0$ depending on $c$, then a sufficiently large $C_1=C_1(c,\zeta)$. In the truncated functional<sup>[truncation](1_spectral.md#20_rectangles/1_spectral::def::truncation)</sup> take $\theta=C_1/h$, $a=\min(\theta/4,1/r)$, with $r\ge1$ whenever there is a step. Put

   $$
    P=\mathbf1_{(\theta/2,\infty)}(B),\qquad
    D=\mathbb E_x\mathcal D(A_x,B)=\Phi(B)-\Phi(\rho).
   $$

   At least half the labels have $\mathcal D(A_x,B)\le2D$ by [truncation](1_spectral.md#20_rectangles/1_spectral::lem::truncation). With $L_M$ denoting left multiplication, set $J=\mathbb E_M L_M^*P L_M$ and $P'=\mathbf1_{(\zeta^2,\infty)}(J)$. Since $\operatorname{tr}J=\operatorname{rank}P\le2/\theta$, the rank of $P'$ is at most $2/(\theta\zeta^2)$. Its unit ball has a $\zeta$-net of size at most

   $$
       (1+2/\zeta)^{4/(\theta\zeta^2)}<e^{h/2},
   $$

   by comparing the disjoint balls of radius $\zeta/2$ about a maximal separated set with the ball of radius $1+\zeta/2$. Two different retained labels $x,x'$ have $P'\widehat x,P'\widehat{x'}$ in the same net ball. Using $J\le P'+\zeta^2 I$ gives

   $$
     \mathbb E_M\|P(\widehat{Mx}-\widehat{Mx'})\|_2^2\le8\zeta^2,
     \qquad \|P(A_x-A_{x'})P\|_1\le2\sqrt8\zeta .
   $$

   The second estimate follows by the rank one bound in [measurement](1_spectral.md#20_rectangles/1_spectral::lem::measurement) and Cauchy–Schwarz.

3. **Accumulation.** Apply [truncation](1_spectral.md#20_rectangles/1_spectral::lem::truncation) to $A_x,B$ and $A_{x'},B$ with the same test $F'_x$, allowed since $a\|F'_x\|_2^2\le ar\le1$. After subtraction,

   $$
               c/4-o(1)\le 4\sqrt{108D}+2\sqrt8\zeta .
   $$

   Thus $D\gg_c1$ by the choice of $\zeta$. Each $B$ is the next $\rho$, and the whole range of $\Phi$ is at most $\log(\theta/a)\ll_c1+\log(2+r/h)$ by [truncation](1_spectral.md#20_rectangles/1_spectral::lem::truncation). Since $r\le d^2$, this is $O_c(K)$, so the steps cannot reach the cutoff. Summing gives the result. $\blacksquare$

---

<a id="20_rectangles/2_stability::def::stable"></a>`def::stable` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Definition (Stability under restriction).**
For a table $U$ in a group $T$ put $D(U)=U^{-1}U$, $h(U)=\log|U|$. Say $U$ is stable at cost $\xi$ on $V_a$ if every nonempty $U'\subseteq U$ with $h(U')\ge h(U)-\xi$ satisfies

$$
               C_T(D(U'))\cap V_a=C_T(D(U))\cap V_a .
$$

Equivalently, whenever $z\in V_a$ fails to centralize $D(U)$, each left coset of $C_T(z)$ contains less than the fraction $e^{-\xi}$ of $U$. Indeed all left differences of a table lie in a subgroup exactly when the table lies in one of its left cosets.

---

<a id="20_rectangles/2_stability::lem::stable_subtable"></a>`lem::stable_subtable` << [def::stable](#20_rectangles/2_stability::def::stable), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Stable subtable).**
Let $\log|T|\le X$, $a\ge1$ and $Y\subseteq V_a$ be a table. Assume a local unitary model $\pi$ on $V_{aX^{400}}$ of dimension $d\le X^3$, error at most $X^{-1000}$ and fixed trace gap $0<\gamma\le1$.

Suppose all products of at most $\lceil K^2\rceil$ letters of $\pi(D(Y))$ lie within $o(\sqrt d)$ in Hilbert–Schmidt norm of one $r$-dimensional complex matrix subspace. For any $\xi\gg K^3$ there is $U\subseteq Y$ stable at cost $\xi$ on $V_a$ with

$$
        h(Y)-h(U)\ll_\gamma \xi\big(1+\log(2+r/\xi)\big).
$$

For pairwise commuting $Y$ one may always take $r=d$.

**Proof.**

1. **Coset restrictions.** Start with $Y_1=Y$. If $Y_i$ fails stability choose a witnessing $z_i\in V_a$ and let $Y_{i+1}$ be a largest intersection with a left coset of $C_T(z_i)$. This gives $0<h_i=h(Y_i)-h(Y_{i+1})\le\xi$, and $z_i$ centralizes $D(Y_j)$ for every $j>i$. The process stops since cardinalities decrease.

   A difference in $D(Y_i)$ failing to commute with $z_i$ belongs to $V_{2a}$ and commutes with all earlier tests. Thus there are $O_\gamma(K)$ steps by [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain), with $u=a$, $v=2a$, gap $\gamma/2$ and the stated model radius. The steps with $h_i\le\xi/K^2$ cost $O_\gamma(\xi/K)$ altogether.

2. **Larger restrictions.** At a step take $u_0\in Y_i$ and representatives $u\in Y_i$ of all occupied cosets. There are at least $e^{h_i}$ representatives. Label the matrices $x=\pi(u^{-1}u_0)$ by these representatives and take $Z_i=\pi(z_i)$. Read any subsequence of steps in reverse order. The earlier tables in this order commute with the current test in the group, so the additive commutator upper bound of [matrix_chain](#20_rectangles/2_stability::lem::matrix_chain) holds with $\epsilon=2X^{-1000}$.

   For distinct representatives, $x'x^*$ differs from $\pi((u')^{-1}u)$ by at most $X^{-1000}$ in operator norm. The commutator of $z_i$ and $(u')^{-1}u$ is nonidentity and all prefixes of this commutator lie in $V_{6a}$. By the trace gap its matrix differs from $I$ by at least $\sqrt{2\gamma d}$ in Hilbert–Schmidt norm. Comparing the four factors and multiplying by inverse unitaries gives

   $$
         \|[Z_i,x'x^*]_{\rm add}\|_2\ge(\sqrt{2\gamma}-5X^{-1000})\sqrt d.
   $$

   Apply [matrix_chain](#20_rectangles/2_stability::lem::matrix_chain) separately for $2^{-j-1}\xi<h_i\le2^{-j}\xi$ with $h_i>\xi/K^2$, using $c=\gamma$ and $h=2^{-j-1}\xi\gg K$. The subspace hypothesis applies in every order. The total cost of these steps is at most a constant depending on $\gamma$ times

   $$
       \sum_{j\ge0}2^{-j}\xi\big(1+\log(2+2^{j+1}r/\xi)\big)
                         \ll\xi\big(1+\log(2+r/\xi)\big),
   $$

   by summability of $(j+1)2^{-j}$.

3. **Commuting case.** For commuting $Y$, apply [diagonal_approximation](../4_sections/2_blocks.md#4_sections/2_blocks::lem::diagonal_approximation) to $D(Y)$ with base radius $a$. As checked in [trace_blocks](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::trace_blocks), its proof needs only the dimension and multiplicative error bounds. The products are within $\lceil K^2\rceil X^{-340}\sqrt d$ of the space of diagonal matrices in the resulting basis by telescoping, which proves the last assertion. $\blacksquare$
