---
namespace: 2_models/7_compression
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - 1_window.md
  - 6_radial.md
---

# A local unitary model on the displacement ball

<a id="2_models/7_compression::lem::compression"></a>`lem::compression` << [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window), [2_models/1_window::def::projections](1_window.md#2_models/1_window::def::projections), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Compression and polar decomposition).**
A separating admissible projection $E$ of rank $d$ gives a local unitary model $\pi$ of dimension $d$ and error at most $4Q^{-12}$ on $V_R$. For $1\ne x\in V_R$ and $|\lambda|=1$ it satisfies

$$
                  \|\pi(x)-\lambda I\|\ge 10^{-4}-Q^{-12}.
$$

**Proof.**
Work on the complexification of the range of $E$. Write $T_x=EU_x E$ restricted to this space. The two off-diagonal blocks of $U_x$ have norms at most $Q^{-6}$ by admissibility. Thus

$$
 \begin{aligned}
  I-T_x^*T_x&=EU_x^*(I-E)U_xE,\qquad 0\preceq I-T_x^*T_x\preceq Q^{-12}I,\\
  T_{xy}-T_xT_y&=EU_x(I-E)U_yE,\qquad
        \|T_{xy}-T_xT_y\|\le Q^{-12}\qquad(x,y,xy\in V_R).
 \end{aligned}
$$

Every $T_x$ is invertible with singular values in $[\sqrt{1-Q^{-12}},1]$. Its unitary polar factor $\pi(x)=T_x(T_x^*T_x)^{-1/2}$ therefore differs from $T_x$ by at most $Q^{-12}$. Since $T_1=I$ and $T_{x^{-1}}=T_x^*$, uniqueness of the polar factor gives $\pi(1)=I$ and $\pi(x^{-1})=\pi(x)^*$. Replacing the three contractions by their polar factors adds at most $3Q^{-12}$ to the product error. Separation follows by the triangle inequality applied to $T_x-\lambda I$. $\blacksquare$

---

<a id="2_models/7_compression::thm::local_model"></a>`thm::local_model` << [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Theorem (Local model on a displacement window).**
Under the displacement window assumptions, for all sufficiently large $X$ there is a local unitary model $\pi:V_R\to\mathrm U(d)$ of error at most $Q^{-9}$ such that

$$
 \begin{gathered}
   d\ll 10^5+u^{-1}\log|V_{RQ^{250}}|,\\
   \min_{|\lambda|=1}\|\pi(x)-\lambda I\|
                \ge5\cdot10^{-5}\qquad(1\ne x\in V_R).
 \end{gathered}
$$

The dimension bound has an absolute implied constant. The map is defined on the entire displacement ball.

**Proof.**
Choose an auxiliary alphabet by [covering](1_window.md#2_models/1_window::lem::covering). Set

$$
           r=\max\left\{10^5,\left\lceil
                    2\cdot10^5 u^{-1}\log|V_{RQ^{250}}|
                         \right\rceil\right\}.
$$

Since $\log|V_{RQ^{250}}|\le X$, this is at most $X^2$ for large $X$. If no admissible projection at this rank separated the ball, [volume](6_radial.md#2_models/6_radial::lem::volume) would give $\log|V_{RQ^{250}}|\ge10^{-5}ru$, contrary to the choice of $r$. Hence a separating projection of positive rank $d<r$ exists. Apply [compression](#2_models/7_compression::lem::compression) and use $4Q^{-12}\le Q^{-9}$. $\blacksquare$
