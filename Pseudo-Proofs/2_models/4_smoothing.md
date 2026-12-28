---
namespace: 2_models/4_smoothing
imports:
  - 1_window.md
  - 2_selection.md
  - 3_walk.md
  - ../1_foundations/1_notation.md
---

# Two averages of the second moment

Use the symmetric step law of [step_law](3_walk.md#2_models/3_walk::def::step_law), its [center](3_walk.md#2_models/3_walk::def::center), and the assumptions of [failure](1_window.md#2_models/1_window::as::failure). We smooth the second moment in two ways. The first average uses the actual steps. The second gives uniform control for the auxiliary alphabet. The comparison between them will be made using a quadratic minimum.

---

<a id="2_models/4_smoothing::def::averages"></a>`def::averages` << [2_models/3_walk::def::step_law](3_walk.md#2_models/3_walk::def::step_law), [2_models/3_walk::def::center](3_walk.md#2_models/3_walk::def::center), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Averages on operators).**
Use the real Hilbert space of operators on $\mathcal H$, with inner product $\operatorname{tr}(A^*B)$. Write $\|A\|_1$ for the sum of the singular values. For $Q^{20}\le l\le Q^{30}$ put

$$
 \begin{aligned}
 C&=\mathbb E_\mu b_y b_y^*,\qquad
 \mathcal T_g(A)=U_g A U_g^*,\qquad
 \Phi=\mathbb E_\mu\mathcal T_y,\qquad \Phi_\sigma=\mathbb E_\sigma\mathcal T_s,\\
 V^{(0)}&=(I+(l-1)(I-\Phi))^{-1} C,\qquad
 a=n X^{-100},\qquad V^{(1)}=\mathbb E_{d\sim\nu_a}\mathcal T_d V^{(0)} .
 \end{aligned}
$$

Both averaging maps are self-adjoint contractions by symmetry. In particular

$$
 V^{(0)}=\frac1l\sum_{j\ge0}(1-1/l)^j\Phi^j(C),\qquad
 V^{(1)}=(I+(a-1)(I-\Phi_\sigma))^{-1} V^{(0)} .
$$

Both operators are positive semidefinite of trace $F$.

---

<a id="2_models/4_smoothing::lem::rotated_moment"></a>`lem::rotated_moment` << [def::averages](#2_models/4_smoothing::def::averages), [2_models/3_walk::def::step_law](3_walk.md#2_models/3_walk::def::step_law), [2_models/3_walk::def::center](3_walk.md#2_models/3_walk::def::center), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window)

**Lemma (Rotating the original second moment).**
For $d\sim\nu_a$,

$$
          \|\mathbb E_d\mathcal T_d C-C\|_1\ll X^{-50}F .
$$

**Proof.**
By [domination](3_walk.md#2_models/3_walk::lem::domination), symmetry of $\nu_a$ and $a/n=X^{-100}$,

$$
    \mathbb E_d\langle U_dw,B U_dw\rangle
         =\mathbb E_{d,y}\|(U_{d^{-1}yd}-I)w\|^2
         \le(1-a/n)^{-1} F.
$$

Write $q_d=U_dw-w$. Expand the left side using $Bw=-tz$ from [drift](3_walk.md#2_models/3_walk::lem::drift) to obtain

$$
      \mathbb E_d\langle q_d,Bq_d\rangle
            \le O(X^{-100})F+2t\mathbb E_d\langle z,q_d\rangle.
$$

Use $\|z+q_d\|=\|U_dw-v\|\le\|z\|+\|\beta(d)\|$ and expand squares. This gives

$$
      2\langle z,q_d\rangle
           \le 2\|z\|\|\beta(d)\|+\|\beta(d)\|^2.
$$

The [entry](2_selection.md#2_models/2_selection::def::entry) estimates and [mean_square](2_selection.md#2_models/2_selection::lem::mean_square) give $\mathbb E_d\|\beta(d)\|^2\le a\mathcal E(v)\le X^{-600}$. Thus the last term in the energy bound is at most

$$
         O(X^{206}F)(X^{-100}X^{-300}+X^{-600})=o(X^{-100})F.
$$

Now $U_db_y-b_{dyd^{-1}}=U_d(U_y-I)(w-U_d^*w)$. Averaging its squared norm over independent $d,y$ gives $O(X^{-100})F$ by symmetry and the preceding energy bound. Since

$$
       \|pp^*-qq^*\|_1\le(\|p\|+\|q\|)\|p-q\|,
$$

Cauchy–Schwarz shows that $C'=\mathbb E_{d,y}b_{dyd^{-1}}b_{dyd^{-1}}^*$ is within $O(X^{-50})F$ in trace norm of $\mathbb E_d\mathcal T_d C$. Its trace is consequently $F+O(X^{-50})F$. Also $C'\preceq(1-a/n)^{-1}C$ by [domination](3_walk.md#2_models/3_walk::lem::domination). The trace norm of their positive difference equals the trace difference, giving $\|C'-C\|_1\ll X^{-50}F$. The triangle inequality concludes the proof. $\blacksquare$

---

<a id="2_models/4_smoothing::lem::smoothing"></a>`lem::smoothing` << [def::averages](#2_models/4_smoothing::def::averages), [2_models/3_walk::def::step_law](3_walk.md#2_models/3_walk::def::step_law), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric)

**Lemma (Comparison and commutators).**
The two averages satisfy

$$
 \begin{aligned}
       \|V^{(1)}-V^{(0)}\|_2&\ll X^{-25}F,\\
    \mathbb E_{\sigma}\|[U_s,V^{(1)}]_{\rm add}\|_2^2&\ll F^2/a,\\
    \mathbb E_\mu\|[U_y,V^{(1)}]_{\rm add}\|_2^2&\ll F^2/l.
 \end{aligned}
$$

**Proof.**
For any operator $T$ the mean square commutator under $\mu$ is $2\langle T,(I-\Phi)T\rangle$. The quadratic functional

$$
 \mathcal J(T)=\|T\|_2^2+
          \frac{l-1}{2}\mathbb E_\mu\|[U_y,T]_{\rm add}\|_2^2
                         -2\langle C,T\rangle
$$

has minimum at $V^{(0)}$, by its defining equation. Subtracting the minimum gives the sum of the first two terms evaluated at $T-V^{(0)}$. In particular this difference is at least $\|T-V^{(0)}\|_2^2$. Pairing the defining equation with $V^{(0)}$ and using $\|C\|_2,\|V^{(0)}\|_2\le F$ gives

$$
           \mathbb E_\mu\|[U_y,V^{(0)}]_{\rm add}\|_2^2
                          \le 2F^2/(l-1).
$$

Evaluate $\mathcal J$ on $\mathcal T_d V^{(0)}$ and average under $\nu_a$. The first term is unchanged. Conjugating the commutator back replaces $y$ by $d^{-1}yd$. By [domination](3_walk.md#2_models/3_walk::lem::domination) the second term increases by at most $O(a/n)F^2$, including its coefficient $l-1$. In the linear term transfer the rotation to $C$ by symmetry. By [rotated_moment](#2_models/4_smoothing::lem::rotated_moment) the change in absolute value is at most $O(X^{-50})F^2$. Consequently

$$
       \mathbb E_d\|\mathcal T_d V^{(0)}-V^{(0)}\|_2^2\ll X^{-50}F^2.
$$

Jensen's inequality gives the first claim. Pairing the resolvent equation for $V^{(1)}$ with $V^{(1)}$ gives the second, as in the first resolvent computation. For the third, apply Jensen to the average defining $V^{(1)}$ and use the same conjugation bound on the mean square commutator of $V^{(0)}$. This comparison introduces no factor $l$ in the linear term. $\blacksquare$

---

<a id="2_models/4_smoothing::def::spectral_cut"></a>`def::spectral_cut` << [def::averages](#2_models/4_smoothing::def::averages), [2_models/1_window::def::projections](1_window.md#2_models/1_window::def::projections)

**Definition (Common spectral cut).**
Choose $t_0\in[2F/r,3F/r]$ at distance at least $FX^{-6}$ from the spectrum of $V^{(1)}$. This is possible because any eigenvalue within $FX^{-6}$ of that interval is at least $F/r$, so there are at most $r$ such eigenvalues by the trace bound. The forbidden intervals have total length at most $2rFX^{-6}<F/r$. Set

$$
 E=\mathbf1_{(t_0,\infty)}(V^{(1)}),\qquad
 E_0=\mathbf1_{(t_0,\infty)}(V^{(0)}),\qquad
 e=X^{60}Q^{-100}.
$$

---

<a id="2_models/4_smoothing::lem::projection_bounds"></a>`lem::projection_bounds` << [def::spectral_cut](#2_models/4_smoothing::def::spectral_cut), [def::averages](#2_models/4_smoothing::def::averages), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet), [2_models/1_window::def::projections](1_window.md#2_models/1_window::def::projections)

**Lemma (The cut has small rank and small commutators).**
The cut satisfies

$$
 \begin{gathered}
       \operatorname{rank}E_0=\operatorname{rank}E<r,\qquad
       \|E_0-E\|_2\ll X^{-19},\\
       \max_{s\in\mathcal A}\|[U_s,E]_{\rm add}\|_2\le e,\qquad
       \mathbb E_\mu\|[U_y,E]_{\rm add}\|_2^2\ll X^{12}/l .
 \end{gathered}
$$

If $E$ is nonzero it is admissible, and it meets the additional current-alphabet condition of [witnesses](1_window.md#2_models/1_window::lem::witnesses).

**Proof.**
The trace bound gives $\operatorname{rank}E\le r/2$. In an eigenbasis of $V^{(1)}$, a nonzero entry of $[U,E]_{\rm add}$ has absolute value at most $X^6/F$ times the corresponding absolute entry of $[U,V^{(1)}]_{\rm add}$. This is the inverse gap estimate across $t_0$. Use [smoothing](#2_models/4_smoothing::lem::smoothing) and take the square root of the sum over at most $22X$ letters to bound the maximum by $O(X^{56.5}Q^{-100})\le e$. The same comparison for $\mu$ gives its stated estimate. Each point of $S$ has length at most $\lceil4X\rceil$ in the alphabet, hence operator commutator norm at most $\lceil4X\rceil e<Q^{-6}$.

The operator norm difference between the two averages is at most $O(X^{-25})F<FX^{-6}/2$. For self-adjoint matrices their ordered eigenvalues differ by at most that amount, by the variational characterization of eigenvalues. Thus the ranks agree.

For an eigenvector $p$ of $V^{(0)}$ and an eigenvector $q$ of $V^{(1)}$, the corresponding entry of the difference of averages is their eigenvalue difference times $\langle p,q\rangle$. The corresponding entry of $E_0-E$ is zero on the same side of $t_0$ and has modulus $|\langle p,q\rangle|$ across the cut. Dividing by the gap and summing squares gives the claimed Hilbert–Schmidt estimate. $\blacksquare$
