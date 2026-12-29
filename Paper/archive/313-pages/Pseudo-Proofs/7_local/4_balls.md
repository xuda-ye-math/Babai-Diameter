---
namespace: 7_local/4_balls
imports:
  - 2_trace.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../2_models/7_compression.md
---

# Unitary models on balls of a simple group

---

<a id="7_local/4_balls::def::word_data"></a>`def::word_data` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/2_displacement::def::inverse_gap](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::inverse_gap), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)

**Definition (Word balls and displacement data).**
For a nonabelian finite simple group $T$ let $J$ be a symmetric generating set containing $1$. Use the notation

$$
     B_t=J^{\lfloor t\rfloor},\qquad D_J=D_0(J).
$$

In the real regular representation on the orthogonal complement of the constants take $v$ equal to $D_J$ times a minimizing unit vector for $D_J^{-1}$. Write $U$ for this representation and $V_t$ for its displacement balls at $v$. Thus $J\subseteq V_1$, $B_t\subseteq V_t$ and $\|v\|=D_J$.

---

<a id="7_local/4_balls::lem::large_window"></a>`lem::large_window` << [def::word_data](#7_local/4_balls::def::word_data), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [7_local/2_trace::def::trace_gap](2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Models in the original ambient parameter).**
Let $\log|T|\le X$, with $T$ a classical simple group of sufficiently large natural dimension. Let $(A_t)$ be increasing balls in $T$ satisfying $J\subseteq A_1$ and $A_t\subseteq V_t$ for $t\ge1$. For each fixed $E\ge1000$ there is a fixed integer $B$ such that for all sufficiently large $X$ and any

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

1. **Properness of the larger ball.** Put

   $$
      a=\lceil E/1000\rceil+1,\qquad
      X'=X^a,\qquad b=10^{13}a,\qquad R'=RX^b .
   $$

   Take a sufficiently large fixed integer $c\ge1000$ with $9c\ge1000a$ in [local_model](../2_models/7_compression.md#2_models/7_compression::thm::local_model), and set $B=b+3000c$. The set $W=A_{R'}$ contains $J$ and generates $T$. By the ball axioms,

   $$
       W^{X^{3000c}}\subseteq A_{RX^B}\subseteq V_{D_J}.
   $$

   The mean of the squared displacements is $2D_J^2$ by the calculation in [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison). Hence this product misses an element of $T$. The only nontrivial normal subgroup is $T$ itself, with trivial centralizer, and $\log |T|\le X$. The local model theorem with parameter $X$ gives a model $\pi_0$ on $W$ with the asserted scalar separation, error at most $(X')^{-1000}$ and dimension

   $$
        d_0\ll 1+\frac{\log |A_{RX^B}|}{\log X}
                \le 1+\frac X{\log X}.
   $$

2. **Adding the trace gap.** We have $d_0\le X^2$ for large $X$ and $\log|T|\le X'$. The set $A_1$ generates $T$, hence $A_R$ is nontrivial.

   By [support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support) the natural dimension of $T$ is $O(\sqrt X)$, hence at most $X'$ for large $X$. By [simultaneous](../1_foundations/3_classical.md#1_foundations/3_classical::lem::simultaneous), for $k=10^{12}$ tests, one conjugator of $J$-length at most $(X')^{4k}$ succeeds on at least $k/3$ of them, allowing repetitions. It belongs to $A_{(X')^{4k}}$.

   The volume and separation bounds just proved verify the remaining hypotheses of [tests](2_trace.md#7_local/2_trace::as::tests). Apply [trace_gap](2_trace.md#7_local/2_trace::thm::trace_gap) to $(A_t)$ with ambient parameter $X'$ and inner radius $R$. Its required outer radius is $R(X')^{10^{13}}=R'$. The dimension is at most $3d_0\le X^3$, so it satisfies the claimed volume bound as well. The error is at most $10(X')^{-1000}\le X^{-E}$, and both kinds of separation hold. $\blacksquare$
