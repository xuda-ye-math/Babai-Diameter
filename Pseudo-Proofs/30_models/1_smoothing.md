---
namespace: 30_models/1_smoothing
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../29_support/1_classes.md
  - ../29_support/3_blocks.md
  - ../29_support/4_centers.md
---

# Smoothing on the whole orbit

The projection constructed here need only almost commute in Hilbert–Schmidt norm. We use one equivariant map at every step. A small expansion before projection keeps the dimension estimate local, and its cumulative expansion stays below two.

---

<a id="30_models/1_smoothing::def::path"></a>`def::path` << [29_support/3_blocks::def::cover](../29_support/3_blocks.md#29_support/3_blocks::def::cover), [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (The path and its derivatives).**
Fix an active representative. Write $U,v$ for the representation and vector of [center](../29_support/4_centers.md#29_support/4_centers::prop::center) on $T_i^0$, with the parameters $C_{\rm tiny},m,M,c,\sigma,H_*$ there. Let $\Pi$ be nearest-point projection onto the convex hull of all $U_xv$. With $\eta$ a standard real Gaussian set

$$
 F_0(z)=\Pi(cz),\qquad F(z)=\mathbb E F_0(z+\sigma\eta),\qquad
 B(z)=DF(z).
$$

Use $v_0=v$, $v_j=F(v_{j-1})$, $T_j=B(v_{j-1})$ for $1\le j\le M$. A segment is a consecutive string of $a_R=\lceil\log R\rceil$ steps. Its map is $F^{a_R}$ and its derivative at the corresponding point $v_j$ is $T_{j+a_R}\cdots T_{j+1}$. We use $h(A)=\log|A|$ and $D_y=U_y-I$ in these modules.

---

<a id="30_models/1_smoothing::lem::derivatives"></a>`lem::derivatives` << [def::path](#30_models/1_smoothing::def::path), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Bounds without the dimension of the representation).**
The map $F$ is equivariant and $c$-Lipschitz. The operators satisfy

$$
 0\preceq B(z)\preceq c I,\qquad
 \|B(z)-B(w)\|_2\le c\|z-w\|/\sigma,\qquad
 \operatorname{tr} B(z)\ll M H_*+\|z-v\|^2/\sigma^2 .
$$

For $1\le j\le M$ we have

$$
 \begin{gathered}
 \|v_j-v\|\ll M\sigma\sqrt{M H_*}\le R^{1002},\qquad
 \operatorname{tr}T_j\ll M^3 H_*,\\
 \|T_j U_g-U_g T_j\|_2\le R^{-990}\sqrt f\qquad (g\in S_T^R).
 \end{gathered}
$$

**Proof.**
Nearest-point projection is nonexpansive by the two supporting half-space inequalities at the projected points. Equivariance holds for $\Pi$ because the convex hull is invariant under the entire action. It persists under Gaussian smoothing. On a polytope, projection agrees pointwise with one of finitely many projections onto affine spans of faces. Indeed a nearest point in the relative interior of a face has residual perpendicular to that face. Away from the proper affine subspaces where distinct formulas coincide, continuity picks a single formula locally. Thus $DF_0$ is $c$ times an orthogonal projection almost everywhere.

By dominated convergence on difference quotients and differentiation of the Gaussian density,

$$
 B(z)=\mathbb E DF_0(z+\sigma\eta)
      =\sigma^{-1}\mathbb E F_0(z+\sigma\eta)\eta^* .
$$

The first formula gives positivity and the operator bound. In the second, the coordinates of $\eta$ are orthonormal in scalar $L^2$. Apply Bessel's inequality to each component of $F_0(z+\sigma\eta)-F_0(w+\sigma\eta)$ and use the Lipschitz bound.

Write $\delta=c-1$, $z=v+h_0$, $b_x=U_x v-v$ and $F_0(z+\sigma\eta)=v+e$. Express $e$ as a convex combination of $b_x$ and let $q$ be the same average of $\|b_x\|^2$, so $q=-2\langle v,e\rangle$. Comparison with the vertex $v$ gives

$$
 \|e\|^2+\delta q\le2c\langle h_0+\sigma\eta,e\rangle .
$$

Put $a=\delta/(4c\sigma)$ and
$Z=\max_x(a\langle\eta,b_x\rangle-a^2\|b_x\|^2)$.
By Jensen's inequality and then the Gaussian moment formula,

$$
 \mathbb E Z\le\log\mathbb E e^Z
        \le\log\sum_x\exp(-a^2\|b_x\|^2/2)=H_* .
$$

Using $\langle\eta,e\rangle\le a q+Z/a$ and $2c\langle h_0,e\rangle\le\|e\|^2/2+2c^2\|h_0\|^2$ yields

$$
 \mathbb E\|e\|^2+\delta\mathbb E q
    \le4c^2\|h_0\|^2+16c^2\sigma^2 H_*/\delta .
$$

Thus $\operatorname{tr}B(z)=\sigma^{-1}\mathbb E\langle\eta,e\rangle$ has the stated bound and $\|F(v)-v\|\ll\sigma\sqrt{M H_*}$. Each step in the path has length at most twice this value since $c^M<2$. Summing proves the displacement and trace bounds, using $M=O(K)=R^{o(1)}$ and $H_*\le fR$ by [center](../29_support/4_centers.md#29_support/4_centers::prop::center). Finally $\|U_gv_{j-1}-v_{j-1}\|\le2R$ by equivariance. The Lipschitz estimate for $B$ applies because $B(U_gz)=U_g B(z)U_g^*$. $\blacksquare$

---

<a id="30_models/1_smoothing::lem::cut"></a>`lem::cut` << [def::path](#30_models/1_smoothing::def::path), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (One projection for the whole path).**
There is an orthogonal projection $P_0$ with

$$
 \operatorname{rank}P_0\ll M^4 H_*,\qquad
 \max_{g\in S_T^R}\|P_0U_g-U_gP_0\|_2\le R^{-250}\sqrt f .
$$

Suppose $y\in S_T^R$ satisfies $\|D_y P_0\|_2\le R^{-85}\sqrt f$. For the derivative $C$ of every segment,

$$
                \|D_y C\|_2+\|C D_y\|_2\le R^{-70}\sqrt f .
$$

**Proof.**
Take $Q_0=\sum_{j=1}^M T_j$ and $\tau=e^{-400}$. By [derivatives](#30_models/1_smoothing::lem::derivatives), $\operatorname{tr}Q_0\ll M^4H_*$. Integrating the number of eigenvalues within $R^{-600}$ of a threshold over $[\tau,2\tau]$ gives a threshold with at most $O(R^{-600}M^4 H_*/\tau^2)$ such eigenvalues. Indeed only eigenvalues above $\tau/2$ can contribute. Let $P_0$ project onto the eigenspaces above this threshold. In the eigenbasis of $Q_0$, the squared commutator norm counts entries crossing the threshold. Rows and columns in the exceptional strip cost at most the preceding count twice by unitarity. The remaining cost is at most

$$
 R^{1200}\|Q_0 U_g-U_g Q_0\|_2^2
 \le R^{1200} M^2 R^{-1980} f .
$$

This proves the assertions about $P_0$.

Write $C_b$ for a prefix derivative of a segment with $b$ steps. Then $\|C_b\|\le2$. For its last factor $T_j$, use $T_j^2\preceq2Q_0$, hence $\|T_j(I-P_0)\|\le2\sqrt\tau$. Moving $D_y$ past $T_j$ and splitting the output of $D_y C_{b-1}$ by $P_0$ gives

$$
 \|D_y C_b\|_2\le 2\sqrt\tau\,\|D_y C_{b-1}\|_2
                          +4\|P_0D_y\|_2+2R^{-990}\sqrt f .
$$

Here $\|P_0D_y\|_2=\|D_yP_0\|_2$ by normality. Start at $b=1$ with $\|D_y C_1\|_2\ll\sqrt{M^3H_*}$ from the trace bound. Since $(2\sqrt\tau)^{a_R-1}\le R^{-190}$ for large $R$, the result follows for $D_y C$. Moving $D_y$ through all the factors costs at most $4a_R R^{-990}\sqrt f$ by [derivatives](#30_models/1_smoothing::lem::derivatives). $\blacksquare$

---

<a id="30_models/1_smoothing::lem::linearization"></a>`lem::linearization` << [def::path](#30_models/1_smoothing::def::path), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Linearization in random directions).**
For a segment starting at $v_j$ write $F_1=F^{a_R}$ and $C=T_{j+a_R}\cdots T_{j+1}$. Suppose $0<r\le R^{1/3}$ and $\|z-v_j\|\le100r$. Let $d$ be a centered, finitely supported random real vector with $\|d\|\le100$ and

$$
 \mathbb E e^{\langle w,d\rangle}\le\exp(R^5\|w\|^2/(2f))
                                  \qquad\text{for all }w.
$$

Then

$$
       \|F_1(z+rd)-F_1(z)-r C d\|_{L^2}\le rR^{-90}.
$$

**Proof.**
We first give the estimate used for a matrix depending on the direction. If $d'$ has the same moment bound with $R^5/f$ replaced by $1/N$, and $Z=Z(Y)$ is any random matrix of operator norm at most four, then

$$
 \mathbb E\|Z d'\|^2\le\frac{64}{N}
           \left(I(d';Y)+\mathbb E\|Z\|_2^2/32\right).
$$

Here $I$ denotes mutual information in natural logarithms, given by the expected relative entropy of the conditional law of the finite input against its marginal. For a fixed matrix $Z$, introduce an independent standard Gaussian $\xi$. The moment bound and the singular values $s_\nu$ give

$$
 \begin{aligned}
 \mathbb E\exp(N\|Zd'\|^2/64)
 &=\mathbb E\exp(\sqrt{N/32}\langle Z^*\xi,d'\rangle)\\
 &\le\mathbb E\exp(\|Z^*\xi\|^2/64)
   =\prod_\nu(1-s_\nu^2/32)^{-1/2}
   \le\exp(\|Z\|_2^2/32).
 \end{aligned}
$$

The last inequality uses $s_\nu^2/32\le1/2$. Apply the entropy inequality $\mathbb E_\mu g\le D(\mu\Vert\nu)+\log\mathbb E_\nu e^g$ to the conditional law of $d'$ given $Y$ relative to its marginal and integrate. This inequality follows from nonnegativity of relative entropy against the tilted law $e^g\nu/\mathbb E_\nu e^g$, itself Jensen's inequality.

At step $i$ of the segment, let $z_*$ be the deterministic iterate of $z$ just before the step, and $d'$ the product of the preceding derivatives applied to $d$. We have $\|z_*-v_{i-1}\|\le200r$ and $\|d'\|\le200$, and may take $N=f/(4R^5)$. Fix $0\le t\le1$. Take $n_s=\lceil R^{400}\rceil$ conditionally independent samples

$$
 W_l=z_*+t r d'+\sigma\eta_l,\qquad
 Z=n_s^{-1}\sum_l DF_0(W_l)-T_i .
$$

With $Y$ the sample tuple, the relative entropy of its conditional law to the product Gaussian centered at $z_*$ is at most $n_s r^2\|d'\|^2/(2\sigma^2)$. Its expectation bounds $I(d';Y)$ since subtracting that information gives the nonnegative relative entropy of the marginal to the same product. Hence $I(d';Y)\le fR^{-1300}$.

The conditional expectation of $Z$ is $B(z_*+t r d')-T_i$ and its squared Hilbert–Schmidt norm is at most $O(r^2/\sigma^2)$ by [derivatives](#30_models/1_smoothing::lem::derivatives). Since $0\preceq DF_0\preceq cI$, its conditional second moment in squared Hilbert–Schmidt norm is at most $c\operatorname{tr}B(z_*+t r d')$. This is $O(M^3 H_*+r^2/\sigma^2)\le fR^2$ by the sharper path bound $\|v_{i-1}-v\|\ll M\sigma\sqrt{M H_*}$ there. Thus

$$
 \mathbb E\|Z\|_2^2\ll r^2/\sigma^2+ fR^2/n_s\le fR^{-397}.
$$

The random matrix estimate applies since $\|Z\|\le 2c$. Taking conditional expectations given $d'$ and using Jensen gives
$\|(B(z_*+t r d')-T_i)d'\|_{L^2}\le R^{-95}$.
Integrate in $t$ to obtain a one-step error at most $rR^{-95}$. The actual error propagated through the remaining Lipschitz maps is multiplied by at most two. Summing over $a_R$ steps proves the claim. $\blacksquare$
