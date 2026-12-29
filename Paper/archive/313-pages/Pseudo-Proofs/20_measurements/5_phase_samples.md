---
namespace: 20_measurements/5_phase_samples
imports:
  - 2_design.md
  - 3_derivative.md
  - ../19_caps/1_windows.md
  - ../19_caps/3_subgaussian.md
  - ../19_caps/4_ratios.md
---

# Preparing the independent phase samples

Use the short model and one commuting test set<sup>[activity](../19_caps/1_windows.md#19_caps/1_windows::def::activity)</sup>. The signal labels and the phases used for independent conjugations will be chosen from that same set.

---

<a id="20_measurements/5_phase_samples::def::input"></a>`def::input` << [19_caps/1_windows::def::activity](../19_caps/1_windows.md#19_caps/1_windows::def::activity), [19_caps/3_subgaussian::def::matching](../19_caps/3_subgaussian.md#19_caps/3_subgaussian::def::matching), [19_caps/4_ratios::def::graph](../19_caps/4_ratios.md#19_caps/4_ratios::def::graph), [20_measurements/2_design::def::geometry](2_design.md#20_measurements/2_design::def::geometry)

**Definition (Labels and central phases).**
Use sets $\mathcal A\subseteq\Psi\subseteq B^+$ with $b_{\mathcal A}=h(\mathcal A)\ge b-h_*$. For $y\in\mathcal A$ and $x\in\Psi$ put

$$
              D_y=\pi(y),\qquad Z_x=\pi(x)=\operatorname{diag}(\chi_i(x)).
$$

On the uniform law on $\Psi$ require the matching bound with constant $L_0=e^{O(W)}$. Take the graph of phase ratios at a threshold $\delta_1$ as in [graph](../19_caps/4_ratios.md#19_caps/4_ratios::def::graph). Use the one-dimensional coordinate spaces as blocks. The first blocks $P_a$ are the active rows and the second blocks $Q_b$ are the columns used by the graph. Take $(a,b)\in\mathcal R$ for the edges. The degree and rank requirements of [geometry](2_design.md#20_measurements/2_design::def::geometry) hold for a fixed $C_b$ by [degree](../19_caps/4_ratios.md#19_caps/4_ratios::lem::degree). Put $\Pi=\sum_a P_a$.

---

<a id="20_measurements/5_phase_samples::lem::select"></a>`lem::select` << [def::input](#20_measurements/5_phase_samples::def::input)

**Lemma (Selecting both sets before optimization).**
Such sets exist with $\Pi$ projecting onto $v_i\ge\theta$, where

$$
    v_i=1-|\mathbb E_\Psi\chi_i|^2,\qquad
    10^{-7}\gamma\le\theta\le2\cdot10^{-7}\gamma,\qquad
    \#\{i:|v_i-\theta|\le e^{-40W}\}
                       \le2\cdot10^7\gamma^{-1} e^{-40W}d .
$$

Moreover $\|(\pi(p_0)-I)(I-\Pi)\|_2\le\sqrt{\gamma d}/100$ for $p_0\in\partial\mathcal A$.

**Proof.**
Apply [restrict](../19_caps/3_subgaussian.md#19_caps/3_subgaussian::lem::restrict) to $B^+$ with $c=10$ to obtain $\Psi$, losing at most $d e^{-10W}=h_*$ by [comparisons](../19_caps/1_windows.md#19_caps/1_windows::lem::comparisons). Choose $\theta$ by averaging on the indicated interval. Take $\delta_1=\sqrt{2-2\sqrt{1-\theta}}$ to get the stated active coordinates. For $M=\mathbb E_\Psi Z_x$,

$$
          \mathbb E_\Psi\|(Z_x-M)(I-\Pi)\|_2^2
            =\sum_{i\notin\Pi}v_i\le 2\cdot10^{-7}\gamma d.
$$

Take $\mathcal A$ where this squared norm is at most $4\cdot10^{-7}\gamma d$, keeping at least half the labels. For $p_0=x^{-1}y$ with $x,y\in\mathcal A$, use the difference $Z_y-Z_x$, multiply by $Z_x^*$ on the left and add the model error $\varepsilon\sqrt d$. This gives the assertion. The law on $\Psi$ is still the original uniform law. $\blacksquare$

---

<a id="20_measurements/5_phase_samples::def::parameters"></a>`def::parameters` << [def::input](#20_measurements/5_phase_samples::def::input), [20_measurements/2_design::def::optimum](2_design.md#20_measurements/2_design::def::optimum)

**Definition (Order of the constants).**
Fix $C_m=C_D=100$ and put

$$
        C_u=3010,\qquad C_t=20 C_u,\qquad C_{\rm del}=30(C_t+C_D).
$$

Use the optimum of [optimum](2_design.md#20_measurements/2_design::def::optimum), with $C_h$ chosen sufficiently large in terms of these constants and the input bounds. The choice of $C_\alpha$ may follow these choices. In estimates used to choose $C_\alpha$ we indicate explicitly when constants are independent of it.

A label difference means the unitary $D_{y_0}^*D_y$ or $Z_{x_0}^*Z_x$, respectively. Its group value is $y_0^{-1}y$ or $x_0^{-1}x$.

---

<a id="20_measurements/5_phase_samples::lem::prepare"></a>`lem::prepare` << [def::parameters](#20_measurements/5_phase_samples::def::parameters), [20_measurements/3_derivative::def::gradients](3_derivative.md#20_measurements/3_derivative::def::gradients)

**Lemma (Restrictions before choosing a spectral cut).**
For any sufficiently large fixed $C'$ depending only on the input and the constants through $C_{\rm del}$, one may choose $C_h$ so that there are restrictions $\mathcal A_1\subseteq\mathcal A$ and $\Psi_1\subseteq\Psi$ with log losses at most $de^{-C'W}$. They satisfy the following.

* All their label differences $U$ preserve each $P_a,Q_b$ and satisfy

  $$
           \|[A_\nu,\widehat U]_{\rm add}\|_2^2
                  \le d e^{-\mathcal L_{1.71}},\qquad
           \|[V,U]_{\rm add}\|_2\le \sqrt d\,e^{-\mathcal L_{1.68}}.
  $$

* One can omit some first blocks, of total rank at most $d e^{-C_{\rm del}W}$, writing $\Pi'$ for the sum of the others and $V'=V\Pi'$. A random diagonal unitary $\xi$ independent of all other choices is obtained as a product of $e^{O(W)}$ differences from $\Psi_1$. It has a group value in $V_{r_* e^{O(W)}}$, with Hilbert–Schmidt model error at most $e^{-90Z_*}\sqrt d$.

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
Apply [derivative_average](3_derivative.md#20_measurements/3_derivative::lem::derivative_average) separately to the two label sets. Their values lie in $V_{r_*}\subseteq V_\rho$ and their unitary differences have Hilbert–Schmidt error at most $\varepsilon\sqrt d$ from the model of the corresponding quotient. By [stopping](2_design.md#20_measurements/2_design::lem::stopping), $j\le2e^{8C_tW}$. Take $C_h>C'+8C_t+10$ to keep each loss below $de^{-(C'+1)W}$, using $f\le d$ and $e^{O(W)}=d^{o(1)}$.

On the retained phase labels apply [restrict](../19_caps/3_subgaussian.md#19_caps/3_subgaussian::lem::restrict) with $c=C'+2$. This keeps the claimed total cost and gives a matching bound $e^{O(W)}$ on $\Psi_1$. The commutator estimates follow from the restriction and [midpoint](3_derivative.md#20_measurements/3_derivative::lem::midpoint), since $e^{-\mathcal L_{1.69}/2}\le e^{-\mathcal L_{1.68}}$.

Apply [robust](../19_caps/4_ratios.md#19_caps/4_ratios::lem::robust) directly from $\Psi$ to $\Psi_1$. The number of exceptional rows is at most $e^{O(W)}de^{-C'W}$, with the coefficient using the matching constant on $\Psi$ and the original threshold.

Each deleted row is one first block. Thus $C'$ can be chosen before $C_h$ to give the stated rank bound. This omission affects the matrices used for sampling. The objective and its derivatives remain the original ones.

Fix a label of $\Psi_1$ and use it as the anchor in [dephase](../19_caps/4_ratios.md#19_caps/4_ratios::lem::dephase). The product there, of length $e^{O(W)}$, provides $\xi$ and the estimate on $T_0$. Its covariance bound follows from [phase_covariance](../19_caps/3_subgaussian.md#19_caps/3_subgaussian::lem::phase_covariance) applied with the new matching constant.

Telescoping on the actual differences gives the model error since all prefixes are in $V_{r_* e^{O(W)}}\subseteq V_L$. All factors preserve $\Pi'$, so commutation with $V'$ costs at most the sum of the bounds for $V$. All these exponents can be fixed independently of $C_\alpha$. $\blacksquare$
