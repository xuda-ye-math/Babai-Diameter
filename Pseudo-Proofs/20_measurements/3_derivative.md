---
namespace: 20_measurements/3_derivative
imports:
  - 1_translates.md
  - 2_design.md
  - ../1_foundations/4_spectral.md
  - ../19_caps/1_windows.md
---

# Derivatives of the trace powers

Use the optimum for block and rectangle data<sup>[geometry](2_design.md#20_measurements/2_design::def::geometry), [optimum](2_design.md#20_measurements/2_design::def::optimum)</sup>, with the local sampling parameters<sup>[sampling_scale](1_translates.md#20_measurements/1_translates::def::sampling_scale)</sup>. We abbreviate $UV-VU$ by $[U,V]_{\rm add}$.

---

<a id="20_measurements/3_derivative::def::gradients"></a>`def::gradients` << [20_measurements/2_design::def::optimum](2_design.md#20_measurements/2_design::def::optimum)

**Definition (Operators in the derivative).**
For each $\nu=(i,\mathcal B)$, $1\le i\le j$, $\mathcal B=\mathcal E$ or $\mathcal J$, use

$$
       S_\nu=\mathcal G_i(R_{i,\mathcal B}^{p-1}),\qquad
       A_\nu=\sqrt{c_{\mathcal B}\alpha S_\nu},\qquad
                 c_{\mathcal E}=1,\quad c_{\mathcal J}=1/2.
$$

Define the contribution to the derivative on block $P_a$ by

$$
 \begin{aligned}
    B_{\nu a}&=(A_\nu^2 D_a)VP_a &&(\mathcal B=\mathcal E),\\
    B_{\nu a}&=\sum_{b\sim a}
       \operatorname{Tr}_2\big(A_\nu^2(I\otimes\overline{Q_b})\big)VP_a
                                           &&(\mathcal B=\mathcal J).
 \end{aligned}
$$

In the first line $A_\nu^2 D_a$ is the operator $A_\nu^2$ applied to the matrix vector $D_a=VP_aV^*$.

---

<a id="20_measurements/3_derivative::lem::stationarity"></a>`lem::stationarity` << [def::gradients](#20_measurements/3_derivative::def::gradients), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (The constraint and the local weights).**
There is $L_0\ge0$ on $H$ such that

$$
       \Pi=V+\sum_{\nu,a} B_{\nu a}+L_0 V,\qquad
       L_0(VV^*-B_*I)=0,\qquad \|L_0 V\|_1\le d/D_*.
$$

Let $q_{\nu a}=\operatorname{Re}\operatorname{tr}((VP_a)^*B_{\nu a})$. For orthonormal bases $(e_{bh})_h$ of the images of $Q_b$ these numbers are

$$
 \begin{aligned}
      q_{\nu a}&=\|A_\nu D_a\|_2^2 &&(\mathcal B=\mathcal E),\\
      q_{\nu a}&=\sum_{b\sim a,h}\|A_\nu(VP_a\otimes\bar e_{bh})\|_2^2
                                           &&(\mathcal B=\mathcal J).
 \end{aligned}
$$

In the last line the norm is for a map from $H$ to $\mathscr H$, with $VP_a\otimes\bar e_{bh}$ sending $x$ to $VP_a x\otimes\bar e_{bh}$. We have

$$
 \begin{gathered}
          \sum_\nu q_{\nu a}\le \operatorname{rank}P_a,\qquad
          \sum_{\nu,a} q_{\nu a}=
             \alpha\sum_{i,\mathcal B}c_{\mathcal B}
                         \operatorname{Tr}R_{i,\mathcal B}^p\le d,\\
          \mathfrak b(A_\nu^2)\le e^{O(\mathcal H)},\qquad
                       \|A_\nu\|_2^2\le d e^{O(W)} .
 \end{gathered}
$$

**Proof.**

1. **The derivative at the minimum.** In differentiation at $V$ replace the objective by the following function of a feasible $X_0$, keeping $A_\nu$ fixed,

   $$
        \Psi(X_0)=\|X_0-\Pi\|_2^2+
          \tfrac12\sum_{\nu=(i,\mathcal E),a}\|A_\nu D_a(X_0)\|_2^2
          +\sum_{\nu=(i,\mathcal J),a,b\sim a,h}
                            \|A_\nu(X_0P_a\otimes\bar e_{bh})\|_2^2 .
   $$

   Indeed the derivative of a trace power contribution is $\tfrac\alpha2\operatorname{Tr}(S_\nu\,d\mathcal B)$ by self-adjointness of $\mathcal G_i$. Both sums are the corresponding linear functionals of $\mathcal B(X_0)$. The first is convex by the positivity argument in [convex](2_design.md#20_measurements/2_design::lem::convex) applied with fixed $S_\nu$, and the second is a squared norm. Their derivative at $V$ in direction $Y$ equals

   $$
                          2\operatorname{Re}\operatorname{tr}
                               \left(Y^*\sum_{\nu,a} B_{\nu a}\right).
   $$

   For the first use $dD_a=YP_aV^*+VP_aY^*$ and positivity of $A_\nu^2 D_a$ as a matrix. For the second the sum over $e_{bh}$ is the partial trace, a positive matrix since its quadratic form is a sum of positive forms. Thus $V$ also minimizes $\Psi$.

2. **The constraint multiplier.** Put $Z=\Pi-V-\sum B_{\nu a}$. The one-sided derivative condition means $V$ maximizes $\operatorname{Re}\operatorname{tr}Z^*X_0$ over the feasible set. Since $Z=Z\Pi$ we can maximize over the whole operator norm ball by replacing $X_0$ by $X_0\Pi$.

   In a singular value decomposition of $Z$, each right singular unit vector with nonzero singular value must be mapped by $V$ to $D_*$ times its paired left vector. Otherwise the maximum $D_*\|Z\|_1$ would not be attained. Hence $Z=L_0V$ with $L_0=(ZZ^*)^{1/2}/D_*$, and $VV^*$ acts by $B_*$ on the support of $L_0$.

3. **Block weights.** Take the inner product of the equation on $P_a$ with $VP_a$. The expressions for $q_{\nu a}$ follow by cyclicity and the partial trace. They are nonnegative, as is $\operatorname{tr}((VP_a)^*L_0 VP_a)$.

   Subtracting $\|VP_a\|_2^2$ from $\operatorname{Re}\operatorname{tr}((VP_a)^*P_a)$ leaves at most $\operatorname{rank}P_a$ by completing the square. Summing bounds $B_*\operatorname{tr}L_0\le d$, so $\|L_0V\|_1=D_*\operatorname{tr}L_0\le d/D_*$. Moving $\mathcal G_i$ back under the trace gives the stated sum of the $q_{\nu a}$.

   For $R=R_{i,\mathcal B}$ use $R^{p-1}\le\|R\|^{p-2}R$. The operator and both marginal bounds on $A_\nu^2$ follow from [convex](2_design.md#20_measurements/2_design::lem::convex), $pW=O(\mathcal H)$ and the definition of $\alpha$, since $\mathcal G_i$ averages unitary conjugations on both factors. Writing $R=R_{i,\mathcal B}$ and using trace preservation and Hölder,

   $$
     \operatorname{Tr}S_\nu=\operatorname{Tr}R^{p-1}
          \le (2d/\alpha)^{(p-2)/(p-1)}(d e^{O(W)})^{1/(p-1)}
          \le d e^{O(W)}/\alpha .
   $$

   Here $\log\alpha/(p-1)=O(W)$, yielding the required Hilbert–Schmidt bound. $\blacksquare$

---

<a id="20_measurements/3_derivative::lem::tensor"></a>`lem::tensor` << [20_measurements/2_design::def::geometry](2_design.md#20_measurements/2_design::def::geometry)

**Lemma (Tensor perturbation using partial traces).**
For a self-adjoint $A$ on $\mathscr H$ suppose both partial traces of $A^2$ are bounded above by $mI$. Then for unitaries $U,U'$ on $H$,

$$
           \|[A,\widehat U-\widehat U']_{\rm add}\|_2
                        \le 4\sqrt m\|U-U'\|_2 .
$$

**Proof.**
Put $D=U-U'$ and expand the difference as $D\otimes\bar U+U'\otimes\bar D$. We have

$$
 \|(D\otimes\bar U)A\|_2^2=
       \operatorname{tr}(D^*D\operatorname{Tr}_2 A^2)\le m\|D\|_2^2 .
$$

Use the other partial trace for the second term and adjoints for multiplication from the other side. $\blacksquare$

---

<a id="20_measurements/3_derivative::lem::derivative_average"></a>`lem::derivative_average` << [def::gradients](#20_measurements/3_derivative::def::gradients)

**Lemma (Mean square commutation).**
For each $\nu=(i,\mathcal B)$ take independent $g,h$ of law $\mu_i$ and put $U=\pi(g)^*\pi(h)$. We have

$$
            \mathbb E\|[A_\nu,\widehat U]_{\rm add}\|_2^2
                          \le d e^{-\mathcal L_{1.73}}.
$$

For an arbitrary nonempty finite family of labels with group values $x\in V_\rho$ one may keep labels at log cost

$$
                  O\big(j(f e^{-C_hW}+1)\big)
$$

such that, for all retained pairs $x,y$, all unitaries $U$ within Hilbert–Schmidt distance $e^{-70Z_*}\sqrt d$ of $\pi(x^{-1}y)$ and all $\nu$,

$$
                   \|[A_\nu,\widehat U]_{\rm add}\|_2^2
                               \le d e^{-\mathcal L_{1.71}} .
$$

**Proof.**
Write $S=S_\nu$, $R=R_{i,\mathcal B}$, $\mathcal P=\mathcal P_i$ and $T=S+e^{-20K}I$. For $x,y>0$,

$$
          (x-y)(\log x-\log y)\ge4(\sqrt x-\sqrt y)^2
$$

by Cauchy–Schwarz on the integral of $1/\sqrt s$ between them. Sum in a spectral basis of $T$ with weights the squared entries of $\widehat U$. Using that $U$ and $U^{-1}$ have the same law gives

$$
   2\mathbb E\|[\sqrt T,\widehat U]_{\rm add}\|_2^2
           \le\operatorname{Tr}((S-\mathcal P S)\log T).
$$

Indeed each of the two mixed products in the expansion has mean $\operatorname{Tr}((\mathcal P T)\log T)$, and $\mathcal P$ preserves the identity. Since $S=zR^{p-1}+(1-z)\mathcal P S$, the trace norm of $S-\mathcal P S$ is at most $2z(1-z)^{-1}\operatorname{Tr}S$. By [stationarity](#20_measurements/3_derivative::lem::stationarity) and [comparisons](../19_caps/1_windows.md#19_caps/1_windows::lem::comparisons), $\|\log T\|=O(K)$ and $\|\sqrt T-\sqrt S\|_2^2\le d^2e^{-20K}$. Multiplying by $c_{\mathcal B}\alpha$ and restoring the original square root gives

$$
     \mathbb E\|[A_\nu,\widehat U]_{\rm add}\|_2^2
       \ll (K) d e^{O(W)}/N+\alpha d^2 e^{-20K}
                  \le d e^{-\mathcal L_{1.73}},
$$

since $d\le e^{2K}$ and $\log\alpha=O(\mathcal H)=o(K)$.

For each $\nu$ choose a fixed $g_0$ such that at least half the $\mu_i$ mass of $h$ satisfies the pointwise squared bound $d e^{-\mathcal L_{1.72}}$ for $\pi(g_0)^*\pi(h)$. Apply [translate](1_translates.md#20_measurements/1_translates::lem::translate) with the estimates from [local_law](1_translates.md#20_measurements/1_translates::lem::local_law) to obtain a common left translator for the retained labels. The difference of two resulting unitaries in the group sense is $\pi(z_0x)^*\pi(z_0y)$ for this translator $z_0$, within Hilbert–Schmidt distance $\varepsilon\sqrt d$ of $\pi(x^{-1}y)$ by local multiplication on $V_{4L}$.

Commutator norms with unitary products are bounded by sums of the individual norms. Applying [tensor](#20_measurements/3_derivative::lem::tensor) with $m=e^{O(\mathcal H)}$ from [stationarity](#20_measurements/3_derivative::lem::stationarity) shows that the replacement of this difference by $U$ costs at most

$$
      4\sqrt m(\varepsilon+e^{-70 Z_*})\sqrt d\le e^{-60 Z_*}\sqrt d
$$

in the tensor commutator. This proves the required bound. Make the restrictions successively for the $2j$ indices. $\blacksquare$

---

<a id="20_measurements/3_derivative::lem::midpoint"></a>`lem::midpoint` << [def::gradients](#20_measurements/3_derivative::def::gradients)

**Lemma (Conjugating the optimum).**
Suppose the unitary $U$ preserves each $P_a,Q_b$ and satisfies the last commutator estimate of [derivative_average](#20_measurements/3_derivative::lem::derivative_average) for all $\nu$. Write $V^\sharp=UVU^*$. Then

$$
 \begin{aligned}
 &\|V^\sharp-V\|_2^2+
 \sum_{\nu=(i,\mathcal E),a}\|A_\nu(D_a(V^\sharp)-D_a)\|_2^2\\
 &\quad+\sum_{\nu=(i,\mathcal J),a,b\sim a,h}
     \|A_\nu((V^\sharp-V)P_a\otimes\bar e_{bh})\|_2^2
                                  \le d e^{-\mathcal L_{1.69}}.
 \end{aligned}
$$

**Proof.**
Use the fixed-coefficient objective $\Psi$ from [stationarity](#20_measurements/3_derivative::lem::stationarity). Its first term is unchanged. In the other terms replacing $V$ by $V^\sharp$ gives the same sums of squares as replacing each $A_\nu$ by $A_\nu\widehat U$. For $\mathcal J$ use $Ue_{bh}$ as bases of the same subspaces and absorb $U^*$ on the input. Using $\widehat U A_\nu$ would give the original values. For either operator, the squared error in the vectors of the sums of squares is bounded by

$$
           \|[A_\nu,\widehat U]_{\rm add}\|_2^2\,
                                \|\mathcal B(V)\| .
$$

This follows by summing outer products of the input vectors, which gives $\mathcal E(V)$ or $\mathcal J(V)$, respectively. The original sum of squared norms is at most $d$ by [stationarity](#20_measurements/3_derivative::lem::stationarity). Using [convex](2_design.md#20_measurements/2_design::lem::convex), the bound on $j$ in [stopping](2_design.md#20_measurements/2_design::lem::stopping) and Cauchy–Schwarz yields

$$
           0\le\Psi(V^\sharp)-\Psi(V)\le d e^{-\mathcal L_{1.70}} .
$$

For $V^m=(V+V^\sharp)/2$ we have $0\le D_a(V^m)\le(D_a+D_a(V^\sharp))/2$. The map $D\mapsto\|A_\nu D\|_2^2$ for $\mathcal E$ is nondecreasing on the positive cone. For $D_2\ge D_1\ge0$ the difference is the real part of $\langle D_2-D_1,A_\nu^2(D_2+D_1)\rangle$, nonnegative by preservation of positive matrices.

Thus the average of each ordinary term at the two endpoints minus its value at $V^m$ is at least $\|A_\nu(D_a(V^\sharp)-D_a)\|_2^2/8$. The rectangle terms and initial quadratic give the corresponding squared differences divided by four by the parallelogram identity. Use $\Psi(V^m)\ge\Psi(V)$ and the last estimate to conclude. $\blacksquare$
