---
namespace: 2_models/5_transfer
imports:
  - ../1_foundations/1_notation.md
  - 1_window.md
  - 2_selection.md
  - 3_walk.md
  - 4_smoothing.md
---

# Transferring projection estimates along random paths

Throughout this module use a fixed $l$ and the projections of [spectral_cut](4_smoothing.md#2_models/4_smoothing::def::spectral_cut) under [failure](1_window.md#2_models/1_window::as::failure). The second moment depends on the principal commutator. The reweighted [paths](3_walk.md#2_models/3_walk::def::paths) lead to its two inputs. We first bound a commutator on average along each path and then control the endpoint using entropy in both directions.

---

<a id="2_models/5_transfer::def::angle"></a>`def::angle` << [2_models/3_walk::def::paths](3_walk.md#2_models/3_walk::def::paths), [2_models/4_smoothing::def::spectral_cut](4_smoothing.md#2_models/4_smoothing::def::spectral_cut), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window)

**Definition (Moving projection and trace).**
For $x=x_{i-1}$ and $g\in P$ put

$$
 E_g=U_g^* E U_g,\qquad
 \chi(g)=\|[E_g,U_x]_{\rm add}\|_2,\qquad
 f(g)=\operatorname{tr}(E_gU_x).
$$

The commutator is measured in the unnormalized Hilbert–Schmidt norm. The trace is real because the representation and projections are real.

---

<a id="2_models/5_transfer::lem::path_angle"></a>`lem::path_angle` << [def::angle](#2_models/5_transfer::def::angle), [2_models/3_walk::def::paths](3_walk.md#2_models/3_walk::def::paths), [2_models/3_walk::def::step_law](3_walk.md#2_models/3_walk::def::step_law), [2_models/4_smoothing::def::averages](4_smoothing.md#2_models/4_smoothing::def::averages), [2_models/4_smoothing::def::spectral_cut](4_smoothing.md#2_models/4_smoothing::def::spectral_cut), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric)

**Lemma (Mean square along the path).**
For either law $\tau$ in $\mathcal L$,

$$
               \mathbb E_{\omega_\tau} \chi(g)^2\le Q^{-7}.
$$

**Proof.**
The term $L_{i-1}(\nu_n*\omega_\tau)$ occurs in $\mu$ with coefficient $\alpha/Z$. Inversion preserves the commutator norm with an orthogonal operator. Conjugation by $U_g$ turns $[E_g,U_x]_{\rm add}$ into $[E,U_{x^g}]_{\rm add}$. By [projection_bounds](4_smoothing.md#2_models/4_smoothing::lem::projection_bounds),

$$
           \mathbb E_{\nu_n*\omega_\tau} \chi(g)^2
                       \ll X^{12}/(\alpha l).
$$

Set $a_1=Q^{188}$. Since $1-1/a_1\le1-1/n$, comparison of the geometric coefficients gives $\nu_{a_1}\le(n/a_1)\nu_n=Q^{12}\nu_n$. Convolving both measures on the right by $\omega_\tau$ preserves the inequality.

For fixed $g$ and independent $d\sim\nu_{a_1}$,

$$
 \mathbb E_d\|E_{dg}-E_g\|_2^2=\mathbb E_d\|E_d-E\|_2^2
            \le a_1\mathbb E_\sigma\|E_s-E\|_2^2\le a_1 \eta^2.
$$

Indeed $E_{dg}-E_g=U_g^*(E_d-E)U_g$. At fixed length $j$ symmetry and independence give $\mathbb E_d E_d=\Phi_\sigma^j E$, so the mean square is $2\langle E,(I-\Phi_\sigma^j)E\rangle$. Apply $1-t^j\le j(1-t)$ on $[-1,1]$ and average the length. The last inequality uses [projection_bounds](4_smoothing.md#2_models/4_smoothing::lem::projection_bounds). Now $|\chi(dg)-\chi(g)|\le2\|E_{dg}-E_g\|_2$, whence

$$
       \mathbb E_{\omega_\tau} \chi(g)^2
          \ll Q^{12} X^{12}/(\alpha l)+a_1 \eta^2
          \ll X^{12}Q^{-7.95}+X^{120}Q^{-12}=o(Q^{-7}).
$$

$\blacksquare$

---

<a id="2_models/5_transfer::lem::trace_change"></a>`lem::trace_change` << [def::angle](#2_models/5_transfer::def::angle), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet), [2_models/4_smoothing::def::spectral_cut](4_smoothing.md#2_models/4_smoothing::def::spectral_cut)

**Lemma (Change of the trace in one step).**
For $s\in\mathcal A$,

$$
        |\Delta_s f(g)|\le2\eta \chi(g)+2\eta^2,\qquad
        \Delta_s f(g)=f(sg)-f(g).
$$

**Proof.**
Put $L=E_{sg}-E_g$. By [projection_bounds](4_smoothing.md#2_models/4_smoothing::lem::projection_bounds), $\|L\|_2\le \eta$. Indeed $L=U_g^*(U_s^*EU_s-E)U_g$. In the decomposition relative to $E_g$, the upper diagonal block of $L$ is negative semidefinite and the lower one positive semidefinite. Their trace norms sum to

$$
        \operatorname{tr}E_g+\operatorname{tr}E_{sg}
                     -2\operatorname{tr}(E_gE_{sg})=\|L\|_2^2 .
$$

Each off-diagonal block of $L$ has Hilbert–Schmidt norm at most $\eta$. The corresponding off-diagonal blocks of $U_x$ have Hilbert–Schmidt norms at most $\chi(g)$. Apply Cauchy–Schwarz to the two cross terms of $\operatorname{tr}(L U_x)$ and the operator norm bound on its diagonal terms. $\blacksquare$

---

<a id="2_models/5_transfer::lem::endpoint"></a>`lem::endpoint` << [def::angle](#2_models/5_transfer::def::angle), [2_models/3_walk::def::paths](3_walk.md#2_models/3_walk::def::paths), [2_models/4_smoothing::def::spectral_cut](4_smoothing.md#2_models/4_smoothing::def::spectral_cut), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric), [2_models/2_selection::def::parameters](2_selection.md#2_models/2_selection::def::parameters), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window)

**Lemma (Endpoint transfer).**
For either $\tau$ in $\mathcal L$,

$$
                   |\mathbb E_\tau f(g_J)-f(1)|\le Q^{-1}.
$$

**Proof.**
Fix $k\le nX^{705}$ with $\mathbb P_\tau(J=k)>0$ and condition on $J=k$. Let $D_k$ be the relative entropy of the conditional path with respect to $k$ independent steps of law $\sigma$. Write $p_j$ for the law of $g_j$ and $q_j$ for the joint law of $(g_j,s_{j+1})$ at this fixed length. Put $q_j^\leftarrow(g,s)=q_j(sg,s^{-1})$. Its first marginal is $p_{j+1}$.

Expanding the logarithm of a conditional path density gives the sum over steps of the expected relative entropies of the next letters given their full past. Replacing each full past by $g_j$ can only decrease that sum, by convexity of $x\log x$. Thus

$$
 \sum_{j<k}D_{\rm KL}(q_j\Vert p_j\otimes\sigma)\le D_k .
$$

Writing $H(p)=-\sum_g p(g)\log p(g)$, each forward summand is

$$
    -H(q_j)+H(p_j)-\mathbb E_{q_j}\log\sigma(s).
$$

The bijection $(g,s)\mapsto(sg,s^{-1})$ preserves the joint entropy, and symmetry of $\sigma$ preserves the expected log letter probability. The change to the reversed summand is therefore $H(p_{j+1})-H(p_j)$. Summing gives

$$
 \sum_{j<k}D_{\rm KL}(q_j^\leftarrow\Vert p_{j+1}\otimes\sigma)
      \le D_k+H(p_k)-H(p_0)\le D_k+X .
$$

To see the last inequality, each [alphabet](1_window.md#2_models/1_window::def::alphabet) letter has $S$-length at most $Q^{1902}$. The endpoint has $S$-length at most $nX^{705}Q^{1902}\le Q^{2103}$ for the retained $k$. Its support has size at most $e^X$ by [window](1_window.md#2_models/1_window::as::window), so $H(p_k)\le X$.

Let $\zeta_k=\mathbb P_\tau(J=k)$ and $\zeta_k^0=\mathbb P_{\rm old}(J=k)$. For every $k$ with $\zeta_k>0$ define $D_k$ by the same conditional law, even for the longer paths. Factoring the density into a length density and a conditional density gives

$$
     D_{\rm KL}(\mathbb P_\tau\Vert\mathbb P_{\rm old})
       =D_{\rm KL}(\zeta\Vert\zeta^0)+\sum_{k:\zeta_k>0}\zeta_k D_k .
$$

For probability laws, $D_{\rm KL}(p\Vert q)\ge0$ by $-\log x\ge1-x$ on applying it to $q/p$ on the support of $p$. Thus by [occupation](3_walk.md#2_models/3_walk::lem::occupation) the sum of $\zeta_k D_k$ over retained lengths is at most $b+2X^2$.

Put $\Delta f(g,s)=\Delta_s f(g)$ and pair distributions with functions by summation. The reversal changes the sign of $\Delta f$. Subtract the forward and reverse product laws and telescope their difference. This yields

$$
 \begin{aligned}
 2(\mathbb E_{p_k}f-f(1))
   &=\sum_{j<k}\langle q_j-q_j^\leftarrow,\Delta f\rangle\\
   &=\sum_{j<k}\langle q_j-p_j\otimes\sigma,\Delta f\rangle
      -\sum_{j<k}\langle q_j^\leftarrow-p_{j+1}\otimes\sigma,\Delta f\rangle\\
   &\hspace{1em}+\langle(p_0-p_k)\otimes\sigma,\Delta f\rangle .
 \end{aligned}
$$

The endpoint term is $O(\eta\sqrt r+\eta^2)$ by [trace_change](#2_models/5_transfer::lem::trace_change) and $\chi(g)\le2\sqrt r$.

For probability laws $p,q$ on a finite set with $\operatorname{supp}p\subseteq\operatorname{supp}q$ and any real function $T$, we have

$$
 |\langle p-q,T\rangle|\le
        \sqrt{2D_{\rm KL}(p\Vert q)}
         \sqrt{\mathbb E_p T^2+\mathbb E_q T^2}.
$$

To see this, split $p-q=(\sqrt p-\sqrt q)(\sqrt p+\sqrt q)$ pointwise and apply Cauchy–Schwarz. The sum of squared differences of square roots is at most the relative entropy, by $-\log x\ge 2(1-\sqrt x)$ applied to $x=q/p$.

Both edge laws are supported on pairs allowed by the corresponding product law. Apply the inequality to the two sums and use Cauchy–Schwarz over the steps, orientations and retained lengths with weights $\zeta_k$. The total relative entropy with these weights is at most $2(b+2X^2)+X$. For the other factor use [trace_change](#2_models/5_transfer::lem::trace_change) at the starting point of each oriented edge. Each squared increment is at most $8\eta^2(\chi(g)^2+\eta^2)$. The edge law and its product law have the same starting marginal, $p_j$ forward and $p_{j+1}$ in reverse. Thus the weighted sum of all the second moments in this factor is at most

$$
 \begin{aligned}
  32\eta^2\mathbb E_\tau\sum_{j=0}^J (\chi(g_j)^2+\eta^2)
    &\le 32\eta^2 nX^{705}
           (\mathbb E_{\omega_\tau} \chi(g)^2+\eta^2)
 \end{aligned}
$$

by the definition of the occupation measure in [paths](3_walk.md#2_models/3_walk::def::paths). For discarded lengths use $|f|\le r$ and the tail in [occupation](3_walk.md#2_models/3_walk::lem::occupation). Consequently

$$
 \begin{aligned}
 |\mathbb E_\tau f(g_J)-f(1)|
   &\ll \eta\sqrt r+\eta^2+
       r e^{-X^{704}}+\sqrt{(b+2X^2+X)n X^{705}}\,\eta
                      \sqrt{\mathbb E_{\omega_\tau} \chi(g)^2+\eta^2}\\
   &\ll \eta\sqrt r+\eta^2+r e^{-X^{704}}+X^{762.5} Q^{-3.5}\le Q^{-1},
 \end{aligned}
$$

using [path_angle](#2_models/5_transfer::lem::path_angle) and $\sqrt n\,\eta=X^{60}$, $b\le X^{700}$ and $X^{762.5}\le Q^{.7625}$. $\blacksquare$

---

<a id="2_models/5_transfer::lem::spectral_mass"></a>`lem::spectral_mass` << [def::angle](#2_models/5_transfer::def::angle), [2_models/3_walk::def::step_law](3_walk.md#2_models/3_walk::def::step_law), [2_models/3_walk::def::center](3_walk.md#2_models/3_walk::def::center), [2_models/4_smoothing::def::averages](4_smoothing.md#2_models/4_smoothing::def::averages), [2_models/4_smoothing::def::spectral_cut](4_smoothing.md#2_models/4_smoothing::def::spectral_cut), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure)

**Lemma (Small mass above the cut).**
For each $Q^{20}\le l\le Q^{30}$,

$$
      \operatorname{tr}(\widetilde E V^{(0)})=o(F),\qquad
             \|(I-\widetilde E)V^{(0)}(I-\widetilde E)\|\le 3F/r .
$$

**Proof.**
The cut $E$ is either zero or an admissible projection with the extra current-alphabet commutator bound by [projection_bounds](4_smoothing.md#2_models/4_smoothing::lem::projection_bounds). By [witnesses](1_window.md#2_models/1_window::lem::witnesses) the norm of $(U_x-I)E$ is at most $2Q^{-1}$. Thus for either endpoint law,

$$
 \begin{aligned}
   \mathbb E_{g\sim\tau}\|(U_{x^g}-I)E\|_2^2
       &=2(\operatorname{rank}E-\mathbb E_{g\sim\tau} f(g))\\
       &\le4rQ^{-2}+2Q^{-1}\le3Q^{-1}.
 \end{aligned}
$$

Indeed $\|(U_x-I)E\|_2^2\le4rQ^{-2}$ by the rank bound. Trace cyclicity gives $f(g)=\operatorname{tr}(EU_{x^g})$ and [endpoint](#2_models/5_transfer::lem::endpoint) bounds the change from $f(1)$.

For $g\sim\tau_+$ put $p=x^g$ and $q=x^{gh_{i-1}}$. The law of $gh_{i-1}$ is the other law in $\mathcal L$. By Markov's inequality and $\|\cdot\|\le\|\cdot\|_2$, except on an event of probability $O(Q^{-1/2})$ both $\|(U_p-I)E\|$ and $\|(U_q-I)E\|$ are at most $Q^{-1/4}$.

The principal commutator is $x_i^g=[p,q]$. Expanding the cocycle of [alphabet](1_window.md#2_models/1_window::def::alphabet) and using $b_{p^{-1}}=-U_p^*b_p$ gives

$$
         b_{[p,q]}=(I-U_{pqp^{-1}})b_p+
                              (U_p-U_{[p,q]})b_q .
$$

On the good event each coefficient after left multiplication by $E$ has norm at most $10 Q^{-1/4}$. Indeed take adjoints and telescope the displacement of $E$ along the at most five factors. The inverse commutator interchanges $p,q$. Both input laws with random inversion occur in [step_law](3_walk.md#2_models/3_walk::def::step_law) with coefficient $\alpha/Z$, and inversion preserves the lengths of the displacement vectors. Hence

$$
 \begin{aligned}
  \mathbb E_{\tau_+}(\|b_p\|^2+\|b_q\|^2)&\le ZF/\alpha,\\
  \mathbb E_{\tau_+}\mathbf1_{\rm good}
        \|E b_{[p,q]^{\pm1}}\|^2
   &\le 200 Q^{-1/2} ZF/\alpha=o(F).
 \end{aligned}
$$

By [tails](3_walk.md#2_models/3_walk::lem::tails) the discarded events and the secondary terms contribute $o(F)$. Hence $\operatorname{tr}(EC)=o(F)$. By [projection_bounds](4_smoothing.md#2_models/4_smoothing::lem::projection_bounds), $\|\widetilde E-E\|=o(1)$. Since $\operatorname{tr}C=F$, also $\operatorname{tr}(\widetilde E C)=o(F)$.

Finally $\widetilde E$ takes the largest eigenvalues of $V^{(0)}$ for its rank. The trace against any orthogonal conjugate of $V^{(0)}$ is no larger, as is seen in the eigenbasis by summing weights in $[0,1]$ of total mass $\operatorname{rank}\widetilde E$. The resolvent equation gives

$$
  \operatorname{tr}(\widetilde E C)
   =\operatorname{tr}(\widetilde E V^{(0)})
      +(l-1)\operatorname{tr}\big(\widetilde E(V^{(0)}-\Phi(V^{(0)}))\big)
   \ge\operatorname{tr}(\widetilde E V^{(0)}).
$$

The complementary operator norm is at most the cut $t_0\le3F/r$. $\blacksquare$
