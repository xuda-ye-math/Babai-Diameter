---
namespace: 21_closures/1_tower
imports:
  - ../1_foundations/1_notation.md
  - ../20_rectangles/1_spectral.md
  - ../7_local/2_trace.md
  - ../7_local/3_chains.md
---

# Centralizer chains in successive quotients

We use increasing balls<sup>[balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)</sup> and a local unitary model<sup>[model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)</sup> on the original group. Weights for matrix tests will detect the kernel at each successive quotient. We use the conventions $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$.

---

<a id="21_closures/1_tower::as::tower_data"></a>`as::tower_data` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Assumption (Centralizer quotients).**
Let $K=\log X\to\infty$ and $H$ be a finite group with increasing balls $V_r$. Assume a local unitary model $\pi$ on $V_{sX^2}$ with $s\ge1$, dimension $d\le X^{10}$, error $\epsilon\le X^{-50}$ and fixed trace gap $0<\gamma\le1$. Let $1\le J=o(\sqrt K)$ be integral. Take $N_j\triangleleft H$ for $1\le j\le J$ and put

$$
     C_0=1,\qquad C_j=\{c\in H:[c,y]\in C_{j-1}\text{ for all }y\in N_j\}.
$$

These are normal subgroups increasing by inclusion. Suppose the image of $N_j\cap V_s$ generates $N_j C_{j-1}/C_{j-1}$. Put

$$
     U=K2^J,\qquad L=\lceil U^{60}\rceil,\qquad
     R_j=sX^2 U^{-80j},\qquad
     m_j=\lceil10^8\gamma^{-2}162^j K\rceil
                   \quad(0\le j\le J).
$$

Since $J\log U=o(K)$, one has $R_J\ge sX$ for large $X$. Put $\pi_0=\pi$ and let $\pi_j(c)$ be conjugation by $\pi_{j-1}(c)$ on the matrix space of the preceding level. These are unitary models on the same domain of dimensions $D_j=d^{2^j}$ and errors $\epsilon_j\le2^j\epsilon$, by comparing left and right multiplication separately.

---

<a id="21_closures/1_tower::lem::tower_weights"></a>`lem::tower_weights` << [as::tower_data](#21_closures/1_tower::as::tower_data), [20_rectangles/1_spectral::def::information](../20_rectangles/1_spectral.md#20_rectangles/1_spectral::def::information)

**Lemma (Weights detecting each kernel).**
Under the centralizer quotient assumptions put $\eta=U^{-25}$, $\alpha_j=j U^{-22}$ and $\beta_j=\sqrt\gamma\,3^{-j}$. For each level there is a positive semidefinite $B_j$ of Hilbert–Schmidt norm one on the $D_j$ dimensional space, satisfying for $c\in V_{R_j}$

$$
  \|\pi_j(c)B_j-B_j\pi_j(c)\|_2\le\eta,\qquad
  \|(\pi_j(c)-I)B_j\|_2
  \begin{cases}
    \le\alpha_j & c\in C_j,\\
    \ge\beta_j & c\notin C_j.
  \end{cases}
$$

**Proof.**

1. **Choice of the weight.** At level zero take $B_0=I/\sqrt d$. The lower bound holds by the trace gap. For the induction write $P=\pi_{j-1}$ and $B=B_{j-1}$. On its matrix space take the unitaries

   $$
      \mathcal U=\{\pi_j(c):c\in V_{R_j}\}
           \cup\{T_y:M\mapsto P(y)M:y\in N_j\cap V_{R_j}\}.
   $$

   For $0\le t\le L$ let $\mathcal D_t$ be the convex hull of the rank one states $bb^*$ of the unit vectors $b\in\mathcal U^t B$. These compact sets are increasing since $I\in\mathcal U$. The maximum state entropy is between zero and $\log D_j\le10U$. Choose $t<L$ with increase at most $10U/L$ to the next maximum and an entropy maximizer $\rho$ on $\mathcal D_t$. Put $B_j=\sqrt\rho$.

   For $V\in\mathcal U$ the midpoint of $\rho$ and $V\rho V^*$ belongs to $\mathcal D_{t+1}$. By [square_roots](../20_rectangles/1_spectral.md#20_rectangles/1_spectral::lem::square_roots) and unitary invariance of entropy,

   $$
       \|VB_j-B_j V\|_2\le\sqrt{40U/L}\le\eta .
   $$

   This proves the first requirement and supplies the same estimate for the left multiplications $T_y$.

2. **Samples from the normal subgroup.** Each sample $b$ is obtained by left and right unitary factors applied to $B$. Combine the left factors in order and likewise the right factors, giving group elements $a,h\in V_{L R_j}$. The product $n=ah$ lies in $N_j$. Indeed the update by a conjugation conjugates $ah$, and the update by $T_y$ multiplies $ah$ on the left by $y$. Comparing both products to the model gives

   $$
      \|b-P(a)B P(h)\|_2\le 2L\epsilon_{j-1},\qquad
      \|b-P(n)B\|_2\le2\eta .
   $$

   In the second estimate we commute $B$ past the combined $P(h)$ just once. All products used at this step and below lie in $V_{20(L+1)R_j}\subseteq V_{R_{j-1}}$, and $L\epsilon_{j-1}=o(\eta)$. For any operator $F$ on this matrix space, $\|FB_j\|_2^2=\operatorname{tr}(F^*F\rho)$ is the average of $\|Fb\|_2^2$ using the convex combination for $\rho$.

3. **Action of the kernel.** For $c\in C_j\cap V_{R_j}$, compare $\pi_j(c)b$ to $P(cnc^{-1})B$ by the sample estimate, commuting $B$ past $P(c^{-1})$ and combining factors. The cost is at most $3\eta+2\epsilon_{j-1}$. Since $cnc^{-1}=n(n^{-1}[c,n]n)$ and the parenthesized factor is in $C_{j-1}$, the induction gives

   $$
        \|P(cnc^{-1})B-P(n)B\|_2\le\alpha_{j-1}+\epsilon_{j-1}.
   $$

   Thus $\|(\pi_j(c)-I)b\|_2\le\alpha_{j-1}+8\eta\le\alpha_j$. Squaring and averaging proves the upper bound.

4. **Detection outside the kernel.** For $c\in V_{R_j}\setminus C_j$, choose $y\in N_j\cap V_s$ with $[c,y]\notin C_{j-1}$ by the generation hypothesis. In the matrix formulas the common right factor $P(c)^*$ can be removed. Hence

   $$
     \begin{aligned}
      \|(\pi_j(c)T_y-T_y\pi_j(c))b\|_2
          &=\|(P(c)P(y)-P(y)P(c))b\|_2\\
          &\ge\|(P(cyn)-P(ycn))B\|_2-5\eta\\
          &\ge\beta_{j-1}-6\eta .
     \end{aligned}
   $$

   For the last line multiply on the left by $P((ycn)^{-1})$ and use $(ycn)^{-1}cyn\notin C_{j-1}$, by normality. Squaring and averaging gives the same lower bound with $B_j$ in place of $b$. Replace $\pi_j(c)$ by $\pi_j(c)-I$ inside the additive commutator and commute $T_y$ past $B_j$. This gives the upper bound

   $$
             2\|(\pi_j(c)-I)B_j\|_2+2\eta .
   $$

   Since $\beta_{j-1}\gg_\gamma U^{-2}$ the lower bound $\beta_j=\beta_{j-1}/3$ follows. $\blacksquare$

---

<a id="21_closures/1_tower::lem::tower_chain"></a>`lem::tower_chain` << [as::tower_data](#21_closures/1_tower::as::tower_data)

**Lemma (Short chains modulo each kernel).**
At every level $0\le j\le J$, if $x_i,y_i\in V_s$ for $1\le i\le m$ satisfy

$$
         [x_i,y_i]\notin C_j,\qquad
         [x_i,y_h]\in C_j\quad(h>i),
$$

then $m<m_j$.

**Proof.**

1. **Encoding.** Suppose we have $m_j$ such pairs and take $m=m_j$. Write $P=\pi_j$ and take $B=B_j$ from [tower_weights](#21_closures/1_tower::lem::tower_weights), with $\alpha_j,\beta_j,\eta$ as there. For a sign sequence $b\in\{-1,1\}^m$ put $e_i=(1+b_i)/2$ and

   $$
       w=y_m^{e_m}\cdots y_1^{e_1},\qquad
       a_i=y_{i-1}^{e_{i-1}}\cdots y_1^{e_1},\qquad
       z=w a_i^{-1}.
   $$

   Modulo $C_j$ all factors of $z$ preceding $y_i^{e_i}$ commute with $x_i$, so $c=[x_i,z]\in C_j$ exactly when $b_i=-1$. All required words fit in $V_{R_j}$ as $m\le U^{10}$ for sufficiently large $X$. Encode $b$ by the unit vector $v_b=B P(w)$ in the Hilbert space of matrices of dimension $D_j^2$.

2. **One bit given its prefix.** For the known prefix choose the contraction

   $$
       Q(M)=\tfrac12\big(P(x_i)M P(a_i)^*-M P(a_i)^*P(x_i)\big).
   $$

   In $Q(v_b)$ replace $P(w)P(a_i)^*$ by $P(z)$, then commute $P(x_i)$ past $B$. Right multiplication by $P(x_i)^*P(z)^*$ leaves the norm unchanged and converts the difference to a modeled group commutator minus the identity, weighted on the left by $B/2$. Comparing the four factors gives

   $$
        \left|\|Q(v_b)\|_2-\tfrac12\|B(P(c)-I)\|_2\right|
                    \le\eta/2+6\epsilon_j .
   $$

   Since $P(c)-I$ is normal, cyclicity gives the same weighted norm with $B$ on the right. As $\alpha_j+\eta+\epsilon_j=o(\beta_j)$, the test norm is below $\beta_j/10$ for sign $-1$ and above $2\beta_j/5$ for sign $1$. Thus $Q^*Q-\beta_j^2 I/12$ is a Hermitian contraction whose quadratic form on $v_b$ has the correct sign with margin at least $\beta_j^2/20$.

3. **Dimension.** By [binary_tests](../7_local/3_chains.md#7_local/3_chains::lem::binary_tests),

   $$
       m\le2(20/\beta_j^2)^2\log(D_j^2)
          \le16000\gamma^{-2}162^j K<m_j .
   $$

   This contradiction proves the assertion. $\blacksquare$

---

<a id="21_closures/1_tower::lem::quotient_chain"></a>`lem::quotient_chain` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (One centralizer quotient).**
Let $H\le T$ with increasing balls $V_u$ in $T$, $a\ge1$ and $N\triangleleft H$ generated by $N\cap V_a$. Let a local unitary model on $V_{aX^2}$ have dimension at most $X^{10}$, error at most $X^{-50}$ and fixed trace gap $0<\gamma\le1$. In $H/C_H(N)$ every chain of successive intersections with point centralizers has fewer than $\lceil10^8\gamma^{-2}162K\rceil$ strict drops, provided the tests and the witnesses of strict drops all lift to $H\cap V_a$. One may start with any subset of the quotient.

**Proof.**
List just the strict drops. At each take a witness removed at that step, so all later witnesses passed this test. Use [tower_chain](#21_closures/1_tower::lem::tower_chain) with balls $H\cap V_u$, $s=a$, $J=1$ and $N_1=N$. The lifted pairs satisfy exactly its commutator conditions. $\blacksquare$
