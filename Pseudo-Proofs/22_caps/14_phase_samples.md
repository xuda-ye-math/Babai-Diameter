---
namespace: 22_caps/14_phase_samples
imports:
  - 10_translates.md
  - 11_design.md
  - 12_derivative.md
  - 1_windows.md
  - 2_local.md
  - 8_subgaussian.md
  - 9_ratios.md
---

# Preparing the independent phase samples

We work with detection data and nested windows<sup>[detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [windows](1_windows.md#22_caps/1_windows::def::windows)</sup>. Write $a=\Gamma/E$, $h(A)=\log |A|$, $\partial A=A^{-1}A$, and use the model $\pi$ with $d\ge f$ as in [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons).

---

<a id="22_caps/14_phase_samples::def::input"></a>`def::input` << [22_caps/2_local::def::alphabet](2_local.md#22_caps/2_local::def::alphabet), [22_caps/8_subgaussian::def::matching](8_subgaussian.md#22_caps/8_subgaussian::def::matching), [22_caps/9_ratios::def::graph](9_ratios.md#22_caps/9_ratios::def::graph), [22_caps/11_design::def::geometry](11_design.md#22_caps/11_design::def::geometry)

**Definition (Labels and central phases).**
Take a local alphabet $\mathcal A$ with $b_{\mathcal A}=h(\mathcal A)\ge(1-O(\eta))\Gamma$, and a finite nonempty label set $\Psi$ with values $\psi(x)$ central in $\langle\mathcal A\rangle$, of $\mathcal A$-length $e^{O(W)}$. In a single orthonormal basis take a partition into coordinate spaces, with the following data.

* For $y\in\mathcal A$ there is a unitary $D_y$ preserving each space, with $\|D_y-\pi(y)\|\le P^{-100}$.
* There are unitaries $Z_x=\operatorname{diag}(\chi_i(x))$ scalar on each space with $\|Z_x-\pi(\psi(x))\|\le P^{-100}$. On the uniform law on $\Psi$ the phases satisfy the matching bound with constant $e^{O(W)}$.

Take the graph of phase ratios at a threshold $\delta_1$ as in [graph](9_ratios.md#22_caps/9_ratios::def::graph). The first blocks $P_a$ are the spaces of active rows, and the second blocks $Q_b$ are the spaces used by columns in the graph. Take $(a,b)\in\mathcal R$ exactly when $P_a\times Q_b$ contains an edge.

Such rectangles consist entirely of edges, by scalarity. The degree and rank requirements of [geometry](11_design.md#22_caps/11_design::def::geometry) hold for a fixed $C_b$ by [degree](9_ratios.md#22_caps/9_ratios::lem::degree). Indeed every active row has a loop, and from any edge one sees the full size of each endpoint space in the opposite degree.

---

<a id="22_caps/14_phase_samples::def::parameters"></a>`def::parameters` << [def::input](#22_caps/14_phase_samples::def::input), [22_caps/11_design::def::optimum](11_design.md#22_caps/11_design::def::optimum)

**Definition (Order of the constants).**
Take fixed $C_s,C_m,C_D\ge100$. We want estimates on products of up to $\exp(C_s W)$ differences and accuracy $\exp(-C_m W)$ on a low spectral subspace. Set

$$
   C_u=10(C_s+C_m+C_D+1),\quad C_t=20 C_u,\quad
   C_{\rm del}=30(C_t+C_D),\qquad
   n=\lceil 100 E\rceil .
$$

Use the optimum of [optimum](11_design.md#22_caps/11_design::def::optimum), with $C_h$ chosen sufficiently large in terms of these constants and the input bounds. The choice of $C_\alpha$ may follow these choices. In estimates used to choose $C_\alpha$ we indicate explicitly when constants are independent of it.

For $\mathcal A$ use its given unitary approximants, and for $\Psi$ use $Z_x$. A label difference means the unitary $D_{y_0}^*D_y$ or $Z_{x_0}^*Z_x$, respectively. Its group value is $y_0^{-1}y$ or $\psi(x_0)^{-1}\psi(x)$.

---

<a id="22_caps/14_phase_samples::lem::prepare"></a>`lem::prepare` << [def::parameters](#22_caps/14_phase_samples::def::parameters), [22_caps/12_derivative::def::gradients](12_derivative.md#22_caps/12_derivative::def::gradients)

**Lemma (Restrictions before choosing a spectral cut).**
For any sufficiently large fixed $C'$ depending only on the input and the constants through $C_{\rm del}$, one may choose $C_h$ so that there are restrictions $\mathcal A_1\subseteq\mathcal A$ and $\Psi_1\subseteq\Psi$ with log losses at most $de^{-C'W}$. They satisfy the following.

* All their label differences $U$ preserve each $P_a,Q_b$ and satisfy

  $$
           \|[A_\nu,\widehat U]_{\rm add}\|_2^2
                  \le d e^{-\mathcal L_{1.71}},\qquad
           \|[V,U]_{\rm add}\|_2\le \sqrt d\,e^{-\mathcal L_{1.68}}.
  $$

* One can omit some first blocks, of total rank at most $d e^{-C_{\rm del}W}$, writing $\Pi'$ for the sum of the others and $V'=V\Pi'$. A random diagonal unitary $\xi$ independent of all other choices is obtained as a product of $e^{O(W)}$ differences from $\Psi_1$. It has a group value of length $e^{O(W)}$ in $\mathcal A$, with model error at most $P^{-90}$.

  For a contraction $Z$ we have $\|\operatorname{Cov}(\xi^*Z\xi)\|\le e^{O(W)}$. Write $\mathcal P_{\mathcal R}'$ for the coordinate projection onto the union of rectangles on the remaining rows. For every $T_0\ge0$ on matrix vectors supported in these rows, with $T_{ii}$ its diagonal row compressions,

  $$
     \|\mathbb E_\xi\widehat\xi^* T_0\widehat\xi\|_2^2
      \le e^{-30K}\|T_0\|_2^2+
       e^{O(W)}\left(\|\mathcal P_{\mathcal R}'T_0\mathcal P_{\mathcal R}'\|_2^2+
                                  \sum_i\|T_{ii}\|_2^2\right).
  $$

* For $U$ any label difference from $\mathcal A_1$, or any realization of $\xi$,

  $$
            \|[U,V']_{\rm add}\|_2\le e^{-\mathcal L_{1.67}}\sqrt d.
  $$

The constants in $O(W)$ here are independent of $C_\alpha$.

**Proof.**
Apply [derivative_average](12_derivative.md#22_caps/12_derivative::lem::derivative_average) separately to the two label sets. Their values lie in $V_\rho$ by [alphabet](2_local.md#22_caps/2_local::def::alphabet) and [sampling_scale](10_translates.md#22_caps/10_translates::def::sampling_scale). The approximating unitary differences have error at most $3P^{-100}$. By [stopping](11_design.md#22_caps/11_design::lem::stopping), $j\le2e^{8C_tW}$. Take $C_h>C'+8C_t+10$ to keep each loss below $de^{-(C'+1)W}$, using $f\le d$ and $e^{O(W)}=d^{o(1)}$.

On the retained phase labels apply [restrict](8_subgaussian.md#22_caps/8_subgaussian::lem::restrict) with $c=C'+2$. This keeps the claimed total cost and gives a matching bound $e^{O(W)}$ on $\Psi_1$. The commutator estimates follow from the restriction and [midpoint](12_derivative.md#22_caps/12_derivative::lem::midpoint), since $e^{-\mathcal L_{1.69}/2}\le e^{-\mathcal L_{1.68}}$.

Apply [robust](9_ratios.md#22_caps/9_ratios::lem::robust) directly from $\Psi$ to $\Psi_1$. The number of exceptional rows is at most $e^{O(W)}de^{-C'W}$, with the coefficient using the matching constant on $\Psi$ and the original threshold.

Omitting whole first blocks that meet these rows costs another factor $e^{C_bW}$. Thus $C'$ can be chosen before $C_h$ to give the stated rank bound. This omission affects the matrices used for sampling. The objective and its derivatives remain the original ones.

Fix a label of $\Psi_1$ and use it as the anchor in [dephase](9_ratios.md#22_caps/9_ratios::lem::dephase). The product there, of length $e^{O(W)}$, provides $\xi$ and the estimate on $T_0$. Its covariance bound follows from [phase_covariance](8_subgaussian.md#22_caps/8_subgaussian::lem::phase_covariance) applied with the new matching constant.

Telescoping on the actual differences gives the model error since the products are in $V_{r_*}\subseteq J_{\rm loc}$. All factors preserve $\Pi'$, so commutation with $V'$ costs at most the sum of the bounds for $V$. All these exponents can be fixed independently of $C_\alpha$. $\blacksquare$
