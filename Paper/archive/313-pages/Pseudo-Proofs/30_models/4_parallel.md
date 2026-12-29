---
namespace: 30_models/4_parallel
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../7_local/2_trace.md
---

# Commuting families with large simple images

A bound independent of $K$ on the number of commuting families will let us take a subgroup of bounded index. The proof uses two lengths of averaging in a local matrix model. We write $[A,B]_{\rm add}=AB-BA$ for matrices.

---

<a id="30_models/4_parallel::lem::correlation"></a>`lem::correlation` << [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Separating two families in the trace).**
Suppose $d=X^{o(1)}$, and $A_j,B_j$ are finitely many pairs of contractions on $\mathbb C^d$. Suppose each $A_j$ and its adjoint have additive commutators of norm at most $X^{-100}$ with every $B_l$ and its adjoint. There is a finitely supported random state $\rho$ with $\mathbb E\rho=I/d$ such that simultaneously for all $j$,

$$
 \left|d^{-1}\operatorname{tr}(A_j B_j)
           -\mathbb E\,\operatorname{tr}(\rho A_j)
                      \operatorname{tr}(\rho B_j)\right|\le X^{-1}.
$$

**Proof.**
Split both factors into real and imaginary Hermitian parts. It suffices to achieve error $X^{-1}/4$ for all resulting pairs $A,B$ with a common random state. The commutator bound persists by linearity.

Start at $I/d$. At each step choose a single $A$, the same for all current states, and apply $M_\pm=(I/2\pm A/4)^{1/2}$. On state $\rho$ take outcome $b$ with probability $p_b=\operatorname{tr}(\rho M_b^2)$ and new state $M_b\rho M_b/p_b$. The average stays $I/d$ since $\sum_b M_b^2=I$. For each $B$,

$$
            \|[M_b,B]_{\rm add}\|\ll X^{-100}.
$$

Indeed $M_b\ge I/2$, so the solution of $M_bZ+ZM_b=[M_b^2,B]_{\rm add}$ is the integral from zero to infinity of $e^{-tM_b}[M_b^2,B]_{\rm add} e^{-tM_b}$.

After $n$ steps write $D_\alpha$ for the ordered product along outcome string $\alpha$, divided by $\sqrt d$. Its probability is $p_\alpha=\|D_\alpha\|_2^2$ and $p_\alpha\rho_\alpha=D_\alpha D_\alpha^*$. In

$$
 [M_bD_\alpha,B]_{\rm add}
       =M_b[D_\alpha,B]_{\rm add}+[M_b,B]_{\rm add}D_\alpha
$$

sum squared Hilbert–Schmidt norms over $\alpha,b$ and take a square root. The first term preserves the previous norm by completeness and the second adds $O(X^{-100})$. Thus

$$
 \mathbb E\|[\sqrt\rho,B]_{\rm add}\|_2^2
        \le 2\sum_\alpha\|[D_\alpha,B]_{\rm add}\|_2^2
        \ll n^2 X^{-200}.
$$

For the inequality take the matrix with off-diagonal blocks $D_\alpha,D_\alpha^*$ and diagonal blocks zero. Its commutator norm in Hilbert–Schmidt space with $\operatorname{diag}(B,B)$ cannot increase on replacing the first matrix by its absolute value, by comparing eigenvalue differences. The top block of that absolute value is $\sqrt{p_\alpha\rho_\alpha}$.

For one measurement on $\rho$ the average drop in state entropy is

$$
 \Delta_\rho=\sum_b p_b\,D(\nu_b\Vert\rho),\qquad
 \nu_b=\sqrt\rho M_b^2\sqrt\rho/p_b,\qquad
 D(C\Vert D)=\operatorname{tr}C(\log C-\log D).
$$

Indeed $\sum_b p_b\nu_b=\rho$ and the new states have the spectra of the $\nu_b$. On the support of $\rho$ we have $D(\nu_b\Vert\rho)\ge\|\sqrt{\nu_b}-\sqrt\rho\|_2^2$ as in [square_roots](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::square_roots). Consequently

$$
 \begin{aligned}
 \tfrac14\big|\operatorname{tr}(\sqrt\rho A\sqrt\rho B)
        -\operatorname{tr}(\rho A)\operatorname{tr}(\rho B)\big|
 &=p_+|\operatorname{tr}((\nu_+-\rho)B)|\\
 &\le 2\sqrt{\Delta_\rho}.
 \end{aligned}
$$

The last step splits the difference of squares into two terms and uses Cauchy–Schwarz. Replacing the symmetrized trace on averaging by $d^{-1}\operatorname{tr}(AB)$ costs $O(nX^{-100})$ by the commutator estimate and $\|\sqrt\rho\|_2=1$. If a pair has error above $X^{-1}/4$, use its $A$ for the next measurement. For $n\le X^4$ this gives an average entropy decrease $\gg X^{-2}$. Since the total decrease is at most $\log d$, the procedure stops earlier. $\blacksquare$

---

<a id="30_models/4_parallel::def::parallel"></a>`def::parallel` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Definition (Tables commuting across indices).**
Put $K=\log X$ and take $k_0$ with $\log K=o(k_0)$ and $k_0=o(K)$. Suppose on $V_{sX^{10^9}}$ in a finite group of log order at most $X$ with increasing balls, $s\ge1$, there is a local unitary model of dimension $d\le\exp(k_0+o(k_0))$, error $\le X^{-10^{10}}$ and fixed trace gap $\gamma>0$.

Take symmetric tables $S_i\subseteq V_s$ containing $1$, commuting elementwise across distinct indices. For each $i$ suppose that $\langle S_i\rangle$ maps onto a nonabelian simple group with the image of $S_i$ of log size at least $\exp(k_0-o(k_0))$, uniformly. Put $r=\lceil\exp(k_0/100)\rceil$ and $\|Z\|_{\rm av}=d^{-1/2}\|Z\|_2$.

---

<a id="30_models/4_parallel::lem::word"></a>`lem::word` << [def::parallel](#30_models/4_parallel::def::parallel), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (A word small on every almost invariant subspace of low rank).**
For one table let $\mathcal U$ be its model matrices. There is a matrix word $Z$ on $\mathcal U$ of length $\le X^{100}$ such that $D_0=(Z-I)/2$ satisfies

$$
 |\operatorname{tr}D_0|\ge d\gamma/3,\qquad
     \|D_0Q\|+\|QD_0\|\le X^{-4}
$$

for every orthogonal projection $Q$ of rank at most $r^4$ with $\|[Q,U]_{\rm add}\|\le X^{-500}$ for $U\in\mathcal U$.

**Proof.**
Starting with $B=0$, add such projections $Q_\nu$ while $\operatorname{tr}((I+B)^{-1}Q_\nu)>X^{-10}$. Each addition increases $\log\det(I+B)$ by at least $X^{-10}/2$ by using $\log(1+t)\ge t/2$ on the eigenvalues of $(I+B)^{-1/2}Q_\nu(I+B)^{-1/2}$. The process terminates in fewer than $X^{20}$ steps, since after $l$ steps the determinant logarithm is at most $d\log(1+l)$.

For each chosen $Q_\nu$ take one letter per distinct simple image. Compress their matrices to $Q_\nu$ and partition by an operator norm net at accuracy $X^{-310}$. The log number of cells is $O(r^8 K)$ by volume comparison in real dimension at most $2r^8$, strictly below the log size of the image. Two letters in the same cell give a left difference with nonidentity image whose matrix word differs from $I$ on $Q_\nu$ by at most $X^{-300}$. The leakage outside the projection costs at most $2X^{-500}$ by its commutator bound.

Combine these differences by a balanced tree of commutators, conjugating one child by a word of length at most $\lceil2X\rceil$ to maintain nontrivial image. This is possible by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) in the simple quotient. With no chosen projections use any letter with nontrivial image. The length recurrence $a\mapsto4a+4\lceil2X\rceil$ on paths of depth $\le\lceil20\log_2 X\rceil$ keeps all lengths below $X^{100}$.

For any particular leaf, follow its projection up the tree. All matrix words used commute with the projection up to $X^{-400}$ by telescoping. A conjugate of a word moving that projection by at most $\epsilon$ in operator norm moves it by at most $\epsilon+2X^{-400}$, by commuting the conjugator past the projection. A product of two words has movement bounded by the sum, and an inverse has the same movement. Writing each commutator as a product of the given child or its inverse with a conjugate of the other sign shows that each level at most doubles the previous error and adds $O(X^{-400})$. Hence $\|D_0 Q_\nu\|\le X^{-260}$.

At termination $\|D_0(I+B)^{1/2}\|^2\le 1+\sum_\nu\|D_0Q_\nu\|^2\le2$. Every admissible $Q$ satisfies $\|(I+B)^{-1/2}Q\|\le X^{-5}$ by the stopping rule. Normality of $D_0$ gives $\|QD_0\|=\|D_0Q\|$. Finally the matrix word differs from the model of its nonidentity value by at most $X^{100-10^{10}}$. The trace gap gives the first inequality. $\blacksquare$

---

<a id="30_models/4_parallel::lem::averages"></a>`lem::averages` << [def::parallel](#30_models/4_parallel::def::parallel), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Two conjugation averages).**
With $\mathcal U,D_0$ as in [word](#30_models/4_parallel::lem::word) there is a random matrix word $W$ of length at most $X^{1805}$ and an average $\mathcal E$ of conjugations by matrix words of length at most $X^{10005}$ such that for an independent copy $W'$,

$$
              \mathbb E\|\mathcal E(W'W^*D_0)\|_{\rm av}^2\le3/r.
$$

**Proof.**
For $a=900,5000$ construct inverse-symmetric distributions of matrix words of length $\le X^{2a+5}$ whose conjugation averages $\mathcal E_a$ satisfy

$$
       \|[\mathcal E_a(Z),U]_{\rm add}\|_2
                   \le X^{-a}\|Z\|_2\qquad (U\in\mathcal U).
$$

On the Hilbert space of matrices start with the identity map $T$. When the Hilbert–Schmidt norm of the map $(\operatorname{Ad}U-I)T$ exceeds $X^{-a}$, replace $T$ by $(T+\operatorname{Ad}(U)T)/2$. This reduces the squared Hilbert–Schmidt norm of $T$ by more than $X^{-2a}/4$ from an initial $d^2$. Each step increases the maximum word length by at most one. At termination take $\mathcal E_a=TT^*$, which corresponds to a symmetric distribution and preserves the bound since $T^*$ is contractive.

Let $W$ have the distribution at $a=900$. For unit vectors $u,v$ put $B=\mathcal E_{900}(uu^*)$. This is positive of trace one. In $[r^{-2}/2,r^{-2}]$ choose a threshold at distance at least $X^{-3}$ from its spectrum, possible since $d,r=X^{o(1)}$. The high projection $Q$ has rank $\le2r^2\le r^4$. Comparing entries in the eigenbasis of $B$ gives $\|[Q,U]_{\rm add}\|\le X^{-800}$ for the letters. Thus [word](#30_models/4_parallel::lem::word) and $B\preceq Q+r^{-2}I$ give

$$
     \mathbb E|\langle u,W^*D_0v\rangle|^2
               =\langle D_0v,B D_0 v\rangle\le2r^{-2}.
$$

Now take $\mathcal E=\mathcal E_{5000}$. For pairs of words in the support of $W',W$ put $A=W'W^*D_0$ and $B=(\mathcal E^*\mathcal E(A))^*$. Both are contractions. Each such $B$ and its adjoint commute up to $\sqrt d X^{-5000}$ with the letters by self-adjointness of the average. Each $A$ is a linear combination of words of length at most $X^{2000}$ with absolute coefficient sum one. Hence [correlation](#30_models/4_parallel::lem::correlation) applies to all these pairs with the same law of $\rho$.

For any fixed state $\rho$, diagonalize it and condition on $W'$. The preceding vector estimate and Cauchy–Schwarz give $\mathbb E|\operatorname{tr}(\rho A)|\le\sqrt2/r$. Since $|\operatorname{tr}(\rho B)|\le1$ and $d^{-1}\operatorname{tr}(AB)=\|\mathcal E(A)\|_{\rm av}^2$, the result follows. $\blacksquare$

---

<a id="30_models/4_parallel::prop::parallel"></a>`prop::parallel` << [def::parallel](#30_models/4_parallel::def::parallel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Proposition (Bounded number of commuting tables).**
The number of tables in [parallel](#30_models/4_parallel::def::parallel) is $O_\gamma(1)$.

**Proof.**
Take at most $\lfloor K^2\rfloor$ of the tables and draw the corresponding words $W_i$ of [averages](#30_models/4_parallel::lem::averages) independently. View unitary matrices as unit vectors in matrix space with norm $\|\cdot\|_{\rm av}$. For a random such vector $N$ write $\rho_N=\mathbb E|N\rangle\langle N|$.

At step $i$ let $M=W_1\cdots W_{i-1}$ and use $W,\mathcal E,D_0$ for table $i$. Put $A_w=\rho_{M w}$ and $B=\rho_{M W}$. Each $A_w$ has the spectrum of $\rho_M$ and $B=\mathbb E_w A_w$. For each $w$ define the positive contraction $F_w$ by

$$
          \langle N,F_w N\rangle=\|\mathcal E(N w^*D_0)\|_{\rm av}^2.
$$

Words in $M$ commute with the conjugating words in $\mathcal E$ up to $X^{-100}$, by commuting each pair of letters at cost at most twice the model error and summing the costs. Thus $\mathcal E(MZ)=M\mathcal E(Z)+O(X^{-100})$ in operator norm for contractions $Z$. With $a_w=\operatorname{tr}(F_w A_w)$, $b_w=\operatorname{tr}(F_w B)$ this gives

$$
            a_w\ge\gamma^2/12,\qquad \mathbb E_w b_w\le4/r .
$$

For the first inequality take $Z=D_0$ and use preservation of trace and [word](#30_models/4_parallel::lem::word). For the second take $Z=W' w^*D_0$ and use [averages](#30_models/4_parallel::lem::averages).

Apply the relative entropy inequality proved in the compression step of [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement) to the binary test $F_w,I-F_w$. One can use the projection onto the first summand after embedding by the isometry $u\mapsto(\sqrt{F_w}u,\sqrt{I-F_w}u)$. Relative entropy is unchanged by the embedding. For singular states add the same proportion of the uniform state to both embedded states and let it tend to zero, using $\operatorname{supp}A_w\subseteq\operatorname{supp}B$. The binary relative entropy is at least $a_w\log(1/b_w)-\log2$. Consequently

$$
 \begin{aligned}
 S(B)-S(\rho_M)&=\mathbb E_w D(A_w\Vert B)\\
         &\ge(\gamma^2/12)\log(r/4)-\log2
          \gg_\gamma k_0 .
 \end{aligned}
$$

The total increase is at most $\log(d^2)=O(k_0)$. This bounds the number considered by a constant independent of $K$, so the cutoff cannot be reached. $\blacksquare$
