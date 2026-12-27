---
namespace: 7_local/3_chains
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/2_blocks.md
  - 2_trace.md
---

# Short centralizer chains

The arguments in this module apply to arbitrary finite groups and increasing balls<sup>[balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)</sup>. The balls need not generate the group. We first bound the depth of an adaptive sequence of binary tests. We then encode witnesses to strict centralizer inclusions by vectors in a matrix space.

---

<a id="7_local/3_chains::lem::binary_tests"></a>`lem::binary_tests` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Adaptive binary tests).**
In a complex space of dimension $D$, let $T_{b_{<i}}$ be a Hermitian contraction for each prefix $b_{<i}=(b_1,\ldots,b_{i-1})$ of a sign sequence of length $m$. Suppose that to every $b\in\{-1,1\}^m$ we can assign a unit vector $v_b$ satisfying

$$
       b_i\langle v_b,T_{b_{<i}}v_b\rangle\ge\delta>0
                                          \qquad(1\le i\le m).
$$

Then $m\le2\delta^{-2}\log D$.

**Proof.**

First let $A$ be Hermitian and $T$ a Hermitian contraction. Write $F(t)=\operatorname{tr}\exp(A+tT)$ and $B=A+tT$. Differentiation gives

$$
  F'(t)=\operatorname{tr}(T e^B),\qquad
  F''(t)=\int_0^1\operatorname{tr}
                   \big(T e^{(1-u)B} T e^{uB}\big)\,du .
$$

For the first formula differentiate the power series and use cyclicity. For the second, differentiating $e^B$ gives the sum of all insertions of $T$ in its series. It equals $\int_0^1 e^{(1-u)B}T e^{uB}\,du$, since the coefficient of $B^a T B^b$ is $\int_0^1(1-u)^a u^b\,du/(a!b!)=1/(a+b+1)!$. The finite dimensional series converge absolutely and locally uniformly, including their derivatives.

In an eigenbasis of $B$ with eigenvalues $\beta_i$, convexity bounds the integrand by

$$
 \sum_{i,j}|T_{ij}|^2 e^{u\beta_i+(1-u)\beta_j}
    \le\sum_{i,j}|T_{ij}|^2 \big(u e^{\beta_i}+(1-u)e^{\beta_j}\big)
    \le F(t).
$$

The last inequality uses that each row and each column of a contraction has squared norm at most one. Thus $G(t)=(F(t)+F(-t))/2$ satisfies $G''\le G$, $G(0)=F(0)$ and $G'(0)=0$. For $t\ge0$,

$$
         G(t)=G(0)\cosh t+
             \int_0^t\sinh(t-s)(G''(s)-G(s))\,ds
                   \le F(0)e^{t^2/2}.
$$

The identity follows by integration by parts twice, and $\cosh t\le e^{t^2/2}$ follows termwise from $(2j)!\ge 2^j j!$.

Now let the signs be independent and uniform, and put $S_i=\sum_{j=1}^i b_j T_{b_{<j}}$. Conditional on $b_{<i}$, use the preceding estimate with $A=\theta S_{i-1}$, $T=T_{b_{<i}}$ and $t=\theta>0$. Iteration from $S_0=0$ yields

$$
       \mathbb E\operatorname{tr}e^{\theta S_m}\le D e^{m\theta^2/2}.
$$

Every realized $S_m$ has largest eigenvalue at least $\delta m$ by testing on $v_b$. Thus $e^{\theta\delta m}\le D e^{m\theta^2/2}$. Take $\theta=\delta$ and take logarithms. $\blacksquare$

---

<a id="7_local/3_chains::lem::short_chain"></a>`lem::short_chain` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [7_local/2_trace::def::trace_gap](2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Ordinary centralizers in a short ball).**
Let a local unitary model $\pi$ on $V_R$ have dimension $d$, trace gap $0<\gamma<1$ and error at most $\omega$ with $100\omega\le\gamma$. Suppose $u,v\ge1$ and $m$ successive strict drops of

$$
             V_v\cap\bigcap_{j\le i} C_G(x_j),
                              \qquad x_j\in V_u ,
$$

are witnessed, starting at $V_v$. If $R\ge 2u+4mv$, then

$$
                    m\le256\gamma^{-2}\log d .
$$

In particular, if $m_0=\lceil10^4\gamma^{-2}\log(2d)\rceil$ and $R\ge10(u+m_0v)$, there are fewer than $m_0$ strict drops. This also holds when the candidate set $V_v$ is replaced by a subset.

**Proof.**

Keep only the $m$ tests giving strict drops and renumber them. We can choose $y_i\in V_v$ with $[x_i,y_i]\ne1$ and $[x_j,y_i]=1$ for $j<i$. Deleting tests preserves these witnesses. The same selection works for strict drops inside any subset of $V_v$.

For a sign sequence $b$ put $e_i=(1+b_i)/2$ and define

$$
      w_b=y_m^{e_m}\cdots y_1^{e_1},\qquad
      v_b=d^{-1/2}\pi(w_b),\qquad
      a_i=y_{i-1}^{e_{i-1}}\cdots y_1^{e_1} .
$$

Here $a_1=1$. In the Hilbert–Schmidt space of dimension $d^2$, $v_b$ is a unit vector. The element $a_i$ is determined by $b_{<i}$. Since all $y_j$ for $j>i$ commute with $x_i$,

$$
         [x_i,w_b a_i^{-1}]=1\quad\Longleftrightarrow\quad b_i=-1.
$$

Define operators

$$
    L_i(A)=\tfrac12\big(\pi(x_i)A-A\pi(x_i)\big),\qquad
    R_i(A)=A\pi(a_i)^*,\qquad
    T_{b_{<i}}=R_i^*L_i^* L_i R_i-(\gamma/4) I .
$$

The first is contractive and the second is unitary. Hence $T_{b_{<i}}$ is a Hermitian contraction. Put $z=w_b a_i^{-1}$. Replacing $R_i v_b$ by $\pi(z)/\sqrt d$ costs at most $\omega$ in Hilbert–Schmidt norm. Multiplying the additive commutator on the right by $\pi(x_i)^*\pi(z)^*$ preserves its norm. In the resulting four-factor product the group commutator costs at most $3\omega/2$ after division by $2\sqrt d$. Every product used lies in $V_{2u+4mv}$. Both norms being compared are at most one. On squaring we obtain

$$
 \left|\|L_i R_i v_b\|_2^2-
      \tfrac12\big(1-d^{-1}\operatorname{Re}\operatorname{tr}\pi([x_i,z])\big)
                  \right|\le 5\omega .
$$

The subtracted expression equals zero for $b_i=-1$ and is at least $\gamma/2$ otherwise. Subtracting $\gamma/4$ from the quadratic form therefore gives signed margin at least $\gamma/8$. By [binary_tests](#7_local/3_chains::lem::binary_tests),

$$
               m\le2(8/\gamma)^2\log(d^2)=256\gamma^{-2}\log d .
$$

Applying this to the first $m_0$ strict drops proves the last assertion. $\blacksquare$

---

<a id="7_local/3_chains::lem::local_diagonal"></a>`lem::local_diagonal` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Simultaneous diagonal approximation on a short domain).**
Let $X$ be sufficiently large, and let a local unitary model on $V_{2R}$ have dimension $d\le X^3$ and error at most $X^{-1000}$. For any pairwise commuting $A\subseteq V_R$, there is a single orthonormal basis and diagonal unitaries $D(a)$ with

$$
                 \|\pi(a)-D(a)\|\le X^{-340}\qquad(a\in A).
$$

No group order bound is needed for this lemma.

**Proof.**

For $a,b\in A$ both products lie in $V_{2R}$, so
$\|\pi(a)\pi(b)-\pi(b)\pi(a)\|\le 2X^{-1000}$. This is the only step using group elements in the proof of [diagonal_approximation](../4_sections/2_blocks.md#4_sections/2_blocks::lem::diagonal_approximation). We spell out the iteration to make the restricted domain explicit.

Start with the full space and the given unitaries. On a current block with pairwise additive commutator norms at most $\alpha$, put $\tau=X^{-350}$. If some unitary $W$ is farther than $\tau$ from every unit scalar, connect its eigenvalues at chordal distance at most $\tau/d$. The graph is disconnected, since a path of at most $d-1$ edges would put all eigenvalues within $\tau$ of one of them in the connected case. Split off one component. In an eigenbasis of $W$, every entry of any unitary crossing the split has modulus at most $d\alpha/\tau$, by the commutator bound. Each off-diagonal block has norm at most $\beta=d^2\alpha/\tau$.

The two diagonal compressions have singular values between $\sqrt{1-\beta^2}$ and one. Replace each by its unitary polar factor at cost at most $\beta^2$. In the commutator of two compressions the two omitted products cost at most $2\beta^2$, and replacing the compressions costs at most $4\beta^2$. Thus the new commutator bound is $\alpha+6\beta^2$. As long as $\alpha\le4X^{-1000}$ we have $\beta\le4X^{-644}$. There are at most $d-1$ splits, and

$$
        2X^{-1000}+6d(4X^{-644})^2\le4X^{-1000}
$$

closes the induction. The off-diagonal part of each matrix has norm at most $\beta$, because the two off-diagonal blocks have orthogonal domains and ranges. Each split therefore changes that matrix by at most $\beta+\beta^2$. At termination choose a unit scalar within $\tau$ on each block. Their direct sum in any basis adapted to the final blocks gives total error at most $5dX^{-644}+\tau\le X^{-340}$. $\blacksquare$

---

<a id="7_local/3_chains::lem::center_model"></a>`lem::center_model` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [7_local/2_trace::def::trace_gap](2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (A local model modulo the center).**
Suppose $0<\gamma<1$ is fixed, $X$ is sufficiently large depending on $\gamma$, and $R\ge1$. On $V_{10R}$ let $\pi$ have dimension $d\le X^3$, trace gap $\gamma$ and error at most $X^{-1000}$.

Let $H\le G$ satisfy $H=\langle H\cap V_R,Z(H)\rangle$. Write $q:H\to H/Z(H)$ and $\overline V_t=q(H\cap V_t)$. Then $\overline V_R$ admits a local unitary model of dimension at most $2d^2$, error at most $X^{-150}$ and trace gap $\gamma/20$.

**Proof.**

1. **Spectral blocks.** Use [local_diagonal](#7_local/3_chains::lem::local_diagonal) on $Z(H)\cap V_{4R}$, with diagonal approximations $D(z)$. Join two basis indices when their entries in every $D(z)$ have distance at most $X^{-170}$. The connected components give orthogonal blocks $E$ of sizes $n_E$. The diameter of the entries on a block for any one $D(z)$ is at most $dX^{-170}$. Thus each $\pi(z)$ is within $2X^{-167}$ of a unitary scalar on each block, in the sense of a single operator norm bound for the direct sum.

   For $u\in H\cap V_R$ we have

   $$
              \|\pi(u)D(z)-D(z)\pi(u)\|
                      \le2X^{-1000}+2X^{-340}\le3X^{-340}.
   $$

   For every pair of indices in distinct blocks some $D(z)$ separates them by more than $X^{-170}$. The preceding inequality bounds the corresponding entry of $\pi(u)$ by $3X^{-170}$. Deleting all such entries costs at most $3dX^{-170}$. The resulting block diagonal contraction has singular values at least $1-3dX^{-170}$. Taking its unitary polar factor gives a block diagonal $U(u)$ satisfying

   $$
             \|U(u)-\pi(u)\|\le6dX^{-170}\le X^{-160}.
   $$

   This construction preserves the identity and adjoints.

2. **Representatives and multiplication.** For each $\bar u\in\overline V_R$ choose a representative $u\in H\cap V_R$. Use the identity for the identity coset, and inverse representatives for distinct inverse cosets. On each matrix space $\operatorname{End}(E)$ use the Hilbert–Schmidt norm and write $\operatorname{Ad}(W)A=WAW^*$. Set

   $$
     m_E=\lceil d/n_E\rceil,\qquad
     \sigma_0(\bar u)=\bigoplus_E
                 \big(\operatorname{Ad}(U(u)|_E)\big)^{\oplus m_E}.
   $$

   Its dimension $D=\sum_E m_E n_E^2$ is between $d^2$ and $2d^2$, because $d n_E\le m_E n_E^2\le d n_E+n_E^2$. For $u,v,w$ representing $\bar u,\bar v,\bar u\bar v$ in the domain, $z=uvw^{-1}\in Z(H)\cap V_{3R}$. By the model product rule,

   $$
          \|U(u)U(v)-\pi(z)U(w)\|
                  \le 3X^{-160}+2X^{-1000}.
   $$

   Replacing $\pi(z)$ by the block scalars costs at most $2X^{-167}$ further. Scalars disappear in conjugation, and $\|\operatorname{Ad}(A)-\operatorname{Ad}(B)\|\le2\|A-B\|$ for unitaries, by expanding the difference on a matrix of Hilbert–Schmidt norm one. The multiplication error of $\sigma_0$ is therefore at most $X^{-155}$.

   Inversion holds exactly except possibly on cosets of order two. On such a coset, the model matrix has square within $X^{-155}$ of $I$. Replace each eigenvalue by the nearer of $1,-1$. This costs at most $X^{-155}$, since for a unit scalar the farther distance is at least one and the product of the distances is $|z^2-1|$ for that eigenvalue $z$. The resulting $\sigma$ preserves identity and inversion and has error at most $4X^{-155}\le X^{-150}$.

3. **The trace gap.** For $\bar u\ne1$ choose $v\in H\cap V_R$ not commuting with $u$. Such a $v$ exists by the generation condition. The group commutator lies in $V_{4R}$. Since $\|\pi([u,v])-I\|_2^2\ge2\gamma d$, comparison of the four factors with the block unitaries gives

   $$
      \|U(u)U(v)-U(v)U(u)\|_2^2\ge(2\gamma-o(1))d .
   $$

   The norm error before squaring is at most $(4X^{-160}+3X^{-1000})\sqrt d$. Put $r_E=|\operatorname{tr}(U(u)|_E)|/n_E$ and subtract from $U(u)$ its nearest block scalar unitary $Z_*$ in Hilbert–Schmidt norm. Since $Z_*$ commutes with $U(v)$, the same squared norm is at most

   $$
                 4\|U(u)-Z_*\|_2^2=8\sum_E n_E(1-r_E).
   $$

   Thus $\sum_E n_E(1-r_E^2)\ge\gamma d/5$. The trace of conjugation by a unitary $A$ is $|\operatorname{tr} A|^2$, by using matrix units in an eigenbasis. Hence

   $$
      D-\operatorname{tr}\sigma_0(\bar u)
           =\sum_E m_E n_E^2(1-r_E^2)
           \ge\gamma d^2/5\ge\gamma D/10 .
   $$

   The sign correction changes the normalized real trace by at most $X^{-155}$, leaving gap at least $\gamma/20$. $\blacksquare$

---

<a id="7_local/3_chains::lem::central_chain"></a>`lem::central_chain` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Centralizer chains modulo the center).**
Fix $0<\gamma<1$ and let $X$ be sufficiently large depending on $\gamma$. Suppose a local unitary model on $V_R$ has dimension $d\le X^3$, trace gap $\gamma$ and error at most $X^{-1000}$. Let $u\ge1$ and

$$
          m=\lceil10^6\gamma^{-2}\log(2d)\rceil,\qquad R\ge100mu .
$$

For any subgroup $H=\langle H\cap V_u,Z(H)\rangle$ and any sequence $a_i\in H\cap V_u$, the decreasing sequence of sets

$$
         \{w\in H\cap V_u:[a_i,w]\in Z(H)\ \text{for all }1\le i\le j\}
                          \qquad(j\ge0)
$$

has fewer than $m$ strict drops from its initial set $H\cap V_u$.

**Proof.**

Use [center_model](#7_local/3_chains::lem::center_model) at radius $R/10$. The generation condition holds there by inclusion. A strict drop gives a witness in $H\cap V_u$ whose image in $H/Z(H)$ commutes with the preceding tests and fails the current one. As $R/10\ge2u+4mu$ and $100X^{-150}\le\gamma/20$, the first $m$ drops would give by [short_chain](#7_local/3_chains::lem::short_chain)

$$
                m\le256(20/\gamma)^2\log(2d^2)
                  \le204800\gamma^{-2}\log(2d)<m ,
$$

a contradiction. $\blacksquare$
