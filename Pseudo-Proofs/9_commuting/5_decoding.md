---
namespace: 9_commuting/5_decoding
imports:
  - ../1_foundations/1_notation.md
  - 1_diagonal.md
  - 2_stability.md
  - 3_information.md
---

# Fourth moments and decoding in reverse order

Use the local data<sup>[window](2_stability.md#9_commuting/2_stability::as::window)</sup> with the parameters in [scales](2_stability.md#9_commuting/2_stability::def::scales). We work on $\mathcal H=\mathbb C^d$ and its tensor square. In this module $[A,B]_{\rm add}=AB-BA$ denotes an additive commutator. Write $U^{\otimes 2}=U\otimes U$.

---

<a id="9_commuting/5_decoding::def::moments"></a>`def::moments` << [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Tensor averages).**
The partial trace $\operatorname{Tr}_2$ is defined by

$$
  \operatorname{tr}(B\operatorname{Tr}_2 A)
                   =\operatorname{tr}((B\otimes I)A)
                    \qquad(B\in\operatorname{End}(\mathcal H)).
$$

Define $\operatorname{Tr}_1$ by exchanging the factors. Both preserve positivity and trace, as is seen by testing rank one projections and the identity. For an orthonormal basis $W=(w_l)$, also viewed as a unitary matrix of columns, let $P(W)$ be the orthogonal projection onto the span of the $w_l\otimes w_l$. It has rank $d$ and both partial traces are $I$. In particular

$$
   \operatorname{tr}(P(W)B^{\otimes2}P(V)(B^{\otimes2})^*)
                =\sum_{i,l}|\langle w_i,B v_l\rangle|^4 .
$$

We call a positive contraction $\mathcal T$ on $\mathcal H^{\otimes2}$ a tensor average here if both partial traces are $I$ and

$$
 \|[\mathcal T,Y^{\otimes2}]_{\rm add}\|_2\le\epsilon_0\sqrt d
    \quad\text{for every unitary }Y\text{ with }\min_{z\in V_\rho}
                    \|Y-\pi(z)\|\le D^{-25}.
$$

Write $\mathcal Y$ for this family of unitaries.

---

<a id="9_commuting/5_decoding::lem::averaging"></a>`lem::averaging` << [def::moments](#9_commuting/5_decoding::def::moments), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Lemma (A short averaging distribution).**
For any positive contraction $\mathcal T_0$ with both partial traces $I$, there is a distribution on $g\in V_{R_{\rm av}}$ for which

$$
      \mathcal T=\mathbb E_g \pi(g)^{\otimes2}
                        \mathcal T_0(\pi(g)^{\otimes2})^*
$$

is a tensor average.

**Proof.**
Start with $B=\mathcal T_0$, so $\|B\|_2^2\le\operatorname{tr}B=d$. If some $W=\pi(y)^{\otimes2}$, $y\in V_\rho$, gives $\|B-WBW^*\|_2>\epsilon_0\sqrt d/4$, replace $B$ by $(B+WBW^*)/2$. This preserves the contraction and partial trace conditions. The squared norm decreases by $\|B-WBW^*\|_2^2/4>\epsilon_0^2d/64$. Thus after at most $64\epsilon_0^{-2}$ steps no such $W$ exists.

Expand the final average. Every conjugating unitary is the tensor square of a product of at most $64\epsilon_0^{-2}$ model matrices. The corresponding group product $g$ belongs to $V_{R_{\rm av}}$, since $64\rho\epsilon_0^{-2}<R_{\rm av}$.

Replacing each matrix product by $\pi(g)$ costs at most $64\epsilon_0^{-2}D^{-100}$ in operator norm before taking the tensor square. Tensoring and conjugating cost at most four times this error times $\|\mathcal T_0\|_2\le\sqrt d$ in Hilbert–Schmidt norm. This is $o(\epsilon_0\sqrt d)$. Replacing $\pi(y)$ by a unitary within $D^{-25}$ adds at most $4D^{-25}\sqrt d$ to the commutator bound. This proves the claim. $\blacksquare$

---

<a id="9_commuting/5_decoding::def::cuts"></a>`def::cuts` << [def::moments](#9_commuting/5_decoding::def::moments), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Definition (A fixed pair of spectral cuts).**
For a tensor average choose

$$
 R=\mathbf1_{[u,\infty)}(\mathcal T),\quad
 Q=\operatorname{Tr}_2R,\quad
 E=\mathbf1_{[t,\infty)}(Q),\quad F=I-E,\quad \beta_0=3\Lambda^2,
$$

where $u\in[1/(3\Lambda),2/(3\Lambda)]$ and $t\in[1/\Lambda,2/\Lambda]$. We require at most $24\Lambda^2\epsilon_0^{1/2}d$ eigenvalues of $\mathcal T$ within $\epsilon_0^{1/2}$ of $u$, and at most $2\Lambda\epsilon_2^{1/2}d$ eigenvalues of $Q$ within $\epsilon_2^{1/2}$ of $t$, counting multiplicities. Both cuts are made before any choice of a basis adapted to a new commuting set.

---

<a id="9_commuting/5_decoding::lem::spectral"></a>`lem::spectral` << [def::moments](#9_commuting/5_decoding::def::moments), [def::cuts](#9_commuting/5_decoding::def::cuts), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Lemma (Uniform estimates for the cuts).**
The cuts exist. They satisfy

$$
 Q,\operatorname{Tr}_1R\preceq\beta_0 I,\qquad
 \operatorname{rank}R\le\beta_0 d,\qquad
 \operatorname{tr}(FQ)\le2d/\Lambda .
$$

Uniformly for $Y\in\mathcal Y$,

$$
 \|[R,Y^{\otimes2}]_{\rm add}\|_2+\|[Q,Y]_{\rm add}\|_2
         \le\epsilon_1\sqrt d,\qquad
 \|[E,Y]_{\rm add}\|_2\le\epsilon_3\sqrt d .
$$

For any orthogonal projection $P$ of rank at most $d$,

$$
             \operatorname{tr}(\mathcal T F^{\otimes2}P F^{\otimes2})
                                  \le 4d/\Lambda .
$$

**Proof.**
Only eigenvalues at least $1/(4\Lambda)$ can lie near the first interval as specified. Their count is at most $4\Lambda d$ by trace. A uniform cut in the interval has probability at most $6\Lambda\epsilon_0^{1/2}$ of being close to any fixed eigenvalue. This gives the first cut by averaging. The second follows by averaging over its own interval, using $d$ eigenvalues. We have $R\preceq3\Lambda\mathcal T$ and $FQF\preceq(2/\Lambda)F$, giving the first bounds.

In a spectral basis of $\mathcal T$, only entries across the cut contribute to the commutator with $R$. Rows or columns near the cut contribute at most their total number by unitarity. For every remaining entry across the cut, divide the corresponding commutator entry for $\mathcal T$ by an eigenvalue difference of modulus at least $\epsilon_0^{1/2}$. Thus

$$
 \|[R,Y^{\otimes2}]_{\rm add}\|_2^2
      \le 48\Lambda^2\epsilon_0^{1/2}d+\epsilon_0 d.
$$

Write $R'=Y^{\otimes2}R(Y^{\otimes2})^*$. The trace norm $\|\cdot\|_1$ cannot increase under partial trace on self-adjoint operators, by decomposing into positive and negative parts. Using also $\operatorname{rank}(R-R')\le2\beta_0d$ gives

$$
 \begin{aligned}
 \|Q-YQY^*\|_2^2
  &\le 2\beta_0\|\operatorname{Tr}_2(R-R')\|_1\\
  &\le 2\beta_0\sqrt{2\beta_0 d}\,\|R-R'\|_2 .
 \end{aligned}
$$

Both commutators together are therefore bounded by $\epsilon_1\sqrt d$ by [scales](2_stability.md#9_commuting/2_stability::def::scales). The second cut gives

$$
       \|[E,Y]_{\rm add}\|_2^2
          \le4\Lambda\epsilon_2^{1/2}d+\epsilon_1^2d/\epsilon_2
          \le\epsilon_3^2 d
$$

by the same entry argument. Finally $\mathcal T\preceq\Lambda^{-1}I+R$ and $F^{\otimes2}P F^{\otimes2}\preceq F\otimes I$. The identity term costs at most $d/\Lambda$ by rank and the projection term at most $\operatorname{tr}(FQ)$. $\blacksquare$

---

<a id="9_commuting/5_decoding::lem::noisy_scores"></a>`lem::noisy_scores` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [3_information::def::information](3_information.md#9_commuting/3_information::def::information)

**Lemma (One set of auxiliary observations for all positions).**
Let $U=(U_1,\ldots,U_n)$ and $Z$ be finite random variables. Given $Z$ let $Q_i=(q_{il})_{l=1}^d$ be known orthonormal bases, $\Pi_i$ the operation of retaining the diagonal in basis $Q_i$, and $B_j,M$ known contractions. Let $A_i$ be a unitary diagonal in $Q_i$, determined by $(U_i,Z)$. Put

$$
 \begin{aligned}
 T_j&=\Pi_j(B_j A_{j-1}^*\cdots A_1^* M A_n^*\cdots A_{j+1}^* B_j),\\
 D_{ji}&=B_j A_{j-1}^*\cdots A_{i+1}^*\qquad(i<j).
 \end{aligned}
$$

Suppose $\mathbb E\sum_{a,b}|\langle q_{ja},D_{ji}q_{ib}\rangle|^4\le\tau d$ for all $i<j$. For any $\sigma>0$ there is an observation $L$ with $\mathsf I(U;L\mid Z)\le nd/\sigma^2$ and there are estimates $\widehat T_j$ from $(Z,L,U_{j+1},\ldots,U_n)$ such that

$$
        \mathbb E\|\widehat T_j-T_j\|_2^2
           \le d\sqrt\tau\big((1+\sigma^2)^{j-1}-1\big).
$$

**Proof.**
Given $U,Z$, add independent complex Gaussian noise to each diagonal entry in its specified basis. The real and imaginary parts are independent with variance $\sigma^2/2$ and mean zero. Write $N_i$ for the noise matrix and $L$ for the lists of noisy diagonal entries of all $A_i+N_i$. Applying [Gaussian](3_information.md#9_commuting/3_information::lem::Gaussian) with reference zero gives the information bound, since the total squared norm of the means is $nd$.

Use the noisy factors only at positions $i<j$, leaving the factors at $i>j$ exact. The difference from $T_j$ expands into terms indexed by nonempty subsets $S\subseteq\{1,\dots,j-1\}$ of factors replaced by noise. Terms with different subsets are orthogonal in conditional mean square, by integrating one centered noise in their symmetric difference.

Fix $S$ and take $i=\max S$. Its term has the form $\Pi_j(D_{ji}N_i^* V)$, where $V$ uses the other $a_0=|S|-1$ noises, interspersed with contractions. Denote conditional expectation over the noises by $\mathbb E_N$. Independence and $\mathbb E_N N_l^*N_l=\mathbb E_N N_lN_l^*=\sigma^2I$ give $\mathbb E_N VV^*\preceq(\sigma^2)^{a_0}I$ by successive averaging from the inside out. Integrating $N_i$ first gives

$$
 \mathbb E_N\|\Pi_j(D_{ji}N_i^*V)\|_2^2
   =\sigma^2\sum_{a,b}|\langle q_{ja},D_{ji}q_{ib}\rangle|^2 v_{ab},
 \qquad v_{ab}=\mathbb E_N|\langle q_{ib},Vq_{ja}\rangle|^2 .
$$

For each $b$, the sum over $a$ of the $v_{ab}$ is at most $(\sigma^2)^{a_0}$. Thus $\sum_{a,b}v_{ab}^2\le d(\sigma^2)^{2a_0}$. Cauchy–Schwarz over indices and data bounds the unconditional term by $d\sqrt\tau(\sigma^2)^{|S|}$. Summation over $S$ proves the claim, including the zero error at $j=1$. $\blacksquare$

---

<a id="9_commuting/5_decoding::lem::concentration"></a>`lem::concentration` << [def::moments](#9_commuting/5_decoding::def::moments), [def::cuts](#9_commuting/5_decoding::def::cuts), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Lemma (Concentration on the lower spectral subspace).**
Let $B\subseteq V_1$ be nonempty and pairwise commuting. In a common basis $Q_*$ let $D_x^0$ be diagonal unitaries with $\|D_x^0-\pi(x)\|\le D^{-25}$, available by [simultaneous](1_diagonal.md#9_commuting/1_diagonal::lem::simultaneous). Suppose

$$
        b_0\ge f/(2k^{0.084}),\qquad \log|B|\ge b_0 .
$$

There are a tensor average with fixed cuts and a subset $B_1\subseteq B$ such that

$$
        \log|B_1|\ge\log|B|-b_0/4,\qquad
        \|(D_x^0-D_y^0)F\|_2\le2\kappa\sqrt d\quad(x,y\in B_1).
$$

**Proof.**

1. **Choosing distributions.** Put $n=\lceil k^{0.086}\rceil$ and $N=\lceil\exp(b_0/4)\rceil$. We choose laws for independent $g_i\in V_{R_{\rm av}}$ and independent $U_i$ uniform on $N$-element subsets of $B$. All the $g_i$ are independent of all the $U_i$. At each position we choose the laws using only the earlier laws. Set

   $$
        G_i=\pi(g_i),\qquad Q_i=G_i^*Q_*,\qquad
        A_i=G_i^*D_{U_i}^0G_i .
   $$

   Start with $g_1=1$, $F_1=I$. At $j\ge2$ form

   $$
       W_{ji}=A_{j-1}^*\cdots A_{i+1}^*Q_i,\qquad
       \mathcal T_0=\frac1{j-1}\sum_{i<j}\mathbb E P(W_{ji}).
   $$

   This is a positive contraction with both partial traces $I$. Use [averaging](#9_commuting/5_decoding::lem::averaging) to choose the law of $g_j$ and [spectral](#9_commuting/5_decoding::lem::spectral) to fix cuts for the resulting tensor average $\mathcal T_j$, writing $F_j$ for its lower projection on $\mathcal H$. The length bound for $g_j$ uses only the averaging procedure, since the random bases enter only through $\mathcal T_0$.

   At position $j$ seek $N$ elements of $B$ with all distinct pairs satisfying

   $$
            \|(D_x^0-D_y^0)F_j\|_2\ge\kappa\sqrt d .
   $$

   At $j=1$ this holds for every pair by the trace gap, the diagonal approximation and local multiplication. If selection ever fails, a maximal separated set has size at most $N-1<\exp(b_0/4)$. Its balls of radius $\kappa\sqrt d$ cover the sample in the displayed distance. The largest class gives $B_1$ and the desired estimate by the triangle inequality. Otherwise use the selection for $U_j$ and continue.

2. **Fourth moments if all positions succeed.** Suppose the selection succeeds throughout. Set $B_j=G_j^*F_jG_j$. The notation of [noisy_scores](#9_commuting/5_decoding::lem::noisy_scores) then gives $D_{ji}Q_i=B_jW_{ji}$. For $j\ge2$, independence of $g_j$ and the earlier data, and the tensor identity of [moments](#9_commuting/5_decoding::def::moments), give

   $$
   \begin{aligned}
   \frac1{j-1}\sum_{i<j}\mathbb E\sum_{a,b}
                  |\langle q_{ja},D_{ji}q_{ib}\rangle|^4
      &=\frac1{j-1}\sum_{i<j}\mathbb E\operatorname{tr}
          \big(P(Q_*)(F_jG_j)^{\otimes2}P(W_{ji})
                            ((F_jG_j)^{\otimes2})^*\big)\\
      &=\operatorname{tr}
          \big(\mathcal T_j F_j^{\otimes2}P(Q_*)F_j^{\otimes2}\big)
        \le 4d/\Lambda .
   \end{aligned}
   $$

   Thus one may take $\tau=4n/\Lambda$ for every pair.

3. **Recovering one position given the suffix.** Reveal

   $$
            Z=(g_1,\ldots,g_n,p),\qquad
            p=\prod_{i=1}^n g_i^{-1}U_i g_i
   $$

   in this order of multiplication. The product is in $V_{3nR_{\rm av}}\subseteq V_{R_{\rm av}^2}$. Use $M=\pi(p)$ in [noisy_scores](#9_commuting/5_decoding::lem::noisy_scores). All partial products are in the same ball, and $\|M-A_1\cdots A_n\|=O(nD^{-25})$. The score matrix $T_j$ therefore differs from

   $$
                 \Pi_j(G_j^*F_jD_{U_j}^0F_j G_j)
   $$

   by $o(\sqrt d)$ in Hilbert–Schmidt norm, uniformly in all outcomes. For a candidate $x$ in the chosen alphabet at $j$ use the score

   $$
              \operatorname{Re}\operatorname{tr}
                        ((G_j^*D_x^0 G_j)^*\widehat T_j).
   $$

   With $T_j$ in place of $\widehat T_j$, diagonal compression can be dropped inside this trace since the candidate is diagonal in the specified basis. The commutator of $F_j$ and each $D_y^0$ has Hilbert–Schmidt norm $o(\sqrt d)$ by [spectral](#9_commuting/5_decoding::lem::spectral), or vanishes for $j=1$. Thus the true answer $y=U_j$ beats any different candidate $x$ by

   $$
     \begin{aligned}
       \operatorname{Re}\operatorname{tr}
               (((D_y^0)^*-(D_x^0)^*)D_y^0F_j)+o(d)
          &=\tfrac12\|(D_x^0-D_y^0)F_j\|_2^2+o(d)\\
          &\ge \kappa^2d/3 .
     \end{aligned}
   $$

   The error in every score is bounded simultaneously by $\sqrt d\|\widehat T_j-T_j\|_2$. Take $\sigma^2=\exp(2k^{0.014})$. The mean squared matrix error divided by $d$ is at most

   $$
             2\sqrt{n/\Lambda}(1+\sigma^2)^n=o(1)
   $$

   since $n\log(1+\sigma^2)=O(k^{0.100})=o(\log\Lambda)$. Maximizing the score thus has error probability $o(1)$ uniformly in $j$, by Markov's inequality.

4. **The entropy contradiction.** With the one auxiliary observation $L$ provided by [noisy_scores](#9_commuting/5_decoding::lem::noisy_scores), the entropy chain rule and [calculus](3_information.md#9_commuting/3_information::lem::calculus) give

   $$
   \begin{aligned}
         \mathsf H(U\mid Z,L)
              &=\sum_{j=1}^n\mathsf H(U_j\mid Z,L,U_{j+1},\ldots,U_n)\\
              &\le n(\log 2+o(1)\log N)=o(n b_0).
   \end{aligned}
   $$

   Here $U=(U_1,\ldots,U_n)$. The conditional information in $L$ is at most $nd/\sigma^2=o(n b_0)$ since $d\le f\exp(k^{0.013})$. Consequently $\mathsf H(U\mid Z)=o(n b_0)$. On the other hand $U$ is independent of the conjugators, so

   $$
         (1-o(1))n b_0/4
                \le\mathsf I(U;Z)\le\mathsf H(p)
                \le H(R_{\rm av}^2)\le Cf .
   $$

   This contradicts $n b_0/f\ge k^{0.002}/2$. Hence the construction stops at a position with the required subset. $\blacksquare$
