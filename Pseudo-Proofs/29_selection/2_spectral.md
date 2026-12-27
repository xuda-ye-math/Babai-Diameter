---
namespace: 29_selection/2_spectral
imports:
  - ../1_foundations/1_notation.md
  - 1_data.md
---

# Spectral cuts of a conjugation average

We identify matrices on $\mathcal H$ with $\mathcal H\otimes\overline{\mathcal H}$, taking $xy^*$ to $x\otimes\overline y$. This is an isometry for the Hilbert–Schmidt norm. Multiplication on the left by $F$ acts by $F\otimes I$, and conjugation by a unitary $U$ acts by $\mathcal R(U)$. We allow positive contractions with partial traces bounded above by the identity.

---

<a id="29_selection/2_spectral::def::moment"></a>`def::moment` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [29_selection/1_data::def::selected](1_data.md#29_selection/1_data::def::selected)

**Definition (Second moment and block projection).**
Write $|Y\rangle$ for the vector associated to a matrix $Y$. Its outer product $|Y\rangle\langle Y|$ has partial traces $YY^*$ on $\mathcal H$ and $\overline{Y^*Y}$ on $\overline{\mathcal H}$, as is seen by taking matrix entries. The second moment of a random matrix $Y$ is $\mathbb E |Y\rangle\langle Y|$.

For an orthogonal family of projections $\Pi_l$ on $\mathcal H$ of ranks at most $r\ge1$, put

$$
                    \Pi=\sum_l\Pi_l,\qquad
                    \mathcal L(Z)=\sum_l\Pi_l Z\Pi_l .
$$

This is the orthogonal projection, on the matrix space, onto the indicated diagonal blocks. It has rank $\sum_l(\operatorname{rank}\Pi_l)^2\le rd$. A unitary preserving every $\Pi_l$ commutes with all of them, and $\mathcal L(ZU)=\mathcal L(Z)U$ for such a unitary $U$.

---

<a id="29_selection/2_spectral::lem::cuts"></a>`lem::cuts` << [29_selection/1_data::def::selection_data](1_data.md#29_selection/1_data::def::selection_data), [29_selection/1_data::def::selected](1_data.md#29_selection/1_data::def::selected), [def::moment](#29_selection/2_spectral::def::moment)

**Lemma (Uniform spectral cuts).**
Let $\mathcal T$ be a positive contraction on $\mathcal H\otimes\overline{\mathcal H}$ with both partial traces at most $I$. We can take

$$
          R=\mathbf1_{[\lambda,\infty)}(\mathcal T),\qquad
          \frac{1}{3\Lambda}\le\lambda\le\frac{2}{3\Lambda}
$$

and then $Q,E_{\rm hi},F$ as in the definition of selected data with $\sigma\in[1/\Lambda,2/\Lambda]$. Both partial traces of $R$ are at most $3\Lambda I$ and $\operatorname{tr}(FQ)\le2d/\Lambda$. The thresholds depend only on $\mathcal T$ and the parameters. They give, for every unitary $U$,

$$
      \|[\mathcal T,\mathcal R(U)]_{\rm add}\|_2\le e^{-E}\sqrt d
      \quad\Longrightarrow\quad
                         \mathcal C(U)\le e^{-E/100}\sqrt d .
$$

**Proof.**
For a positive operator $A$, threshold $s$, unitary $V$ and $u>0$, let $n(s,u)$ count the eigenvalues within distance $u$ of $s$, with multiplicities. In an eigenbasis,

$$
     \|[\mathbf1_{[s,\infty)}(A),V]_{\rm add}\|_2^2
        \le 2n(s,u)+u^{-2}\|[A,V]_{\rm add}\|_2^2.
$$

Indeed the rows and columns with an eigenvalue in the interval contribute at most the first term by unitarity. All other entries crossing the cut have eigenvalue difference at least $u$.

Take $A=\mathcal T$ and $u=e^{-E/2}$. Since $\log\Lambda=o(E)$ and $\operatorname{tr}\mathcal T\le d$, there are at most $4\Lambda d$ eigenvalues that can be counted for any threshold in the given interval. Averaging over it gives a $\lambda$ with $n(\lambda,u)\le 24\Lambda^2ud$. Thus for $U$ satisfying the hypothesis,

$$
    \|[R,\mathcal R(U)]_{\rm add}\|_2^2
       \le(48\Lambda^2e^{-E/2}+e^{-E})d
       \le e^{-2E/5}d .
$$

Also $R\preceq 3\Lambda\mathcal T$, so its partial traces have the stated bound and its rank is at most $3\Lambda d$.

The partial trace is contractive for the trace norm $\|\cdot\|_1$ of self-adjoint matrices. Indeed apply positivity and preservation of trace to their positive and negative parts. It maps $R-\mathcal R(U)R\mathcal R(U)^*$ to $Q-UQU^*$. The first matrix has rank at most $6\Lambda d$. Hence by Cauchy–Schwarz on the singular values,

$$
   \|[Q,U]_{\rm add}\|_2^2
       \le 6\Lambda\|Q-UQU^*\|_1
       \le 6\Lambda\sqrt{6\Lambda d}\ e^{-E/5}\sqrt d
       \le e^{-E/6}d .
$$

For $A=Q$ take $u=e^{-E/24}$. Averaging over $[1/\Lambda,2/\Lambda]$ gives a $\sigma$ with $n(\sigma,u)\le2\Lambda ud$. Consequently

$$
   \|[E_{\rm hi},U]_{\rm add}\|_2^2
       \le(4\Lambda e^{-E/24}+e^{-E/12})d
       \le e^{-E/30}d .
$$

The sum of the two commutator norms is at most $e^{-E/100}\sqrt d$. By the last cut $FQ\preceq(2/\Lambda)I$. $\blacksquare$

---

<a id="29_selection/2_spectral::lem::measurement"></a>`lem::measurement` << [29_selection/1_data::def::selection_data](1_data.md#29_selection/1_data::def::selection_data), [29_selection/1_data::def::selected](1_data.md#29_selection/1_data::def::selected), [def::moment](#29_selection/2_spectral::def::moment)

**Lemma (Measuring a conjugated matrix on blocks).**
Let $Y$ be a random matrix and $G$ an independent random unitary. Suppose the second moment of $Y$ is at most $M\mathcal T_0$ with $M>0$ and a positive contraction $\mathcal T_0$ having both partial traces at most $I$. Use the cuts of [cuts](#29_selection/2_spectral::lem::cuts) for

$$
          \mathcal T=\mathbb E_G\mathcal R(G)\mathcal T_0
                                              \mathcal R(G)^* .
$$

Then for the block projection $\mathcal L$,

$$
             \mathbb E\|\mathcal L(F G Y G^*)\|_2^2
                   \le (r+2)M d/\Lambda .
$$

For any two unitaries $U,U'$ preserving the blocks,

$$
       \operatorname{Re}\operatorname{tr}
                   \big(U^*\mathcal L(F)(U-U')\big)
                     =\tfrac12\|F\Pi(U-U')\|_2^2 .
$$

**Proof.**
Conjugation by $\mathcal R(G)$ preserves the partial trace bounds because each partial trace is conjugated by a unitary on the corresponding factor. By independence the second moment of $GYG^*$ is at most $M\mathcal T$. We have $\mathcal T\preceq R+\Lambda^{-1}I$. Thus for $F_2=F\otimes I$ the expected squared norm is at most

$$
 M\operatorname{tr}(\mathcal L F_2\mathcal T F_2\mathcal L)
     \le M\big(\operatorname{tr}(F_2R)+rd/\Lambda\big)
     =M\big(\operatorname{tr}(FQ)+rd/\Lambda\big).
$$

Apply [cuts](#29_selection/2_spectral::lem::cuts). For the identity use that $(U-U')(U-U')^*=2I-UU'^*-U'U^*$ is block diagonal on $\Pi$. In its trace against $\Pi F\Pi$ one can therefore replace $\Pi F\Pi$ by $\mathcal L(F)$. Expanding the trace gives the formula. $\blacksquare$
