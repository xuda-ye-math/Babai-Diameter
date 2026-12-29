---
namespace: 20_measurements/4_measurements
imports:
  - 1_translates.md
  - 2_design.md
  - 3_derivative.md
  - ../19_caps/1_windows.md
---

# Spectral projections for a shift of the final law

Use the sampling parameters and the optimum of the trace objective<sup>[sampling_scale](1_translates.md#20_measurements/1_translates::def::sampling_scale), [optimum](2_design.md#20_measurements/2_design::def::optimum)</sup>. A shift here is a product of model matrices. In particular it acts exactly unitarily even when the model only multiplies approximately.

---

<a id="20_measurements/4_measurements::def::measurement"></a>`def::measurement` << [20_measurements/2_design::def::geometry](2_design.md#20_measurements/2_design::def::geometry), [20_measurements/2_design::def::optimum](2_design.md#20_measurements/2_design::def::optimum)

**Definition (Averaged operator and its two cuts).**
Let $\mathcal T^0$ be a positive contraction on $\mathscr H$ with both partial traces $I$. Put

$$
       \mathcal T=\mathbb E_G\widehat G^*\mathcal T^0\widehat G
$$

where $G$ is sampled using the final law. Use the spectral projections

$$
  R=\mathbf1_{[u,\infty)}(\mathcal T),\qquad
  Q=\operatorname{Tr}_2R,\qquad
  E_h=\mathbf1_{[\sigma,\infty)}(Q),\qquad F=I-E_h,
$$

where $u\in[1/(3\Lambda),2/(3\Lambda)]$ and $\sigma\in[1/\Lambda,2/\Lambda]$.

---

<a id="20_measurements/4_measurements::lem::complete"></a>`lem::complete` << [20_measurements/2_design::def::geometry](2_design.md#20_measurements/2_design::def::geometry)

**Lemma (Completing the two partial traces).**
If $T_0\ge0$ on $\mathscr H$ has $\mathfrak b(T_0)\le b$ with $b>0$ and $d\ge2$, there exists a positive contraction $\mathcal T^0$ with both partial traces $I$ such that $T_0\le4b\mathcal T^0$.

**Proof.**
Write $Z=T_0/(4b)$, $A=I-\operatorname{Tr}_2 Z$, $B=I-\operatorname{Tr}_1 Z$. Both are between $3I/4$ and $I$ with equal trace. Take $\mathcal T^0=Z+(A\otimes B)/\operatorname{tr}A$. Its norm is at most $1/4+4/(3d)\le1$ and its two partial traces are the required identities. $\blacksquare$

---

<a id="20_measurements/4_measurements::lem::cuts"></a>`lem::cuts` << [def::measurement](#20_measurements/4_measurements::def::measurement)

**Lemma (Spectral estimates).**
There is a choice of the cuts such that

$$
      \mathfrak b(R)\le\beta=3\Lambda^2,\quad
      \operatorname{rank}R\le\beta d,\quad
      \operatorname{tr}(F Q)\le2d/\Lambda,\qquad
                       \mathcal T\le\Lambda^{-1}I+R .
$$

For every unitary $U$ satisfying

$$
                   \|[\mathcal T,\widehat U]_{\rm add}\|_2
                               \le e^{-\mathcal L_{1.68}}\sqrt d
$$

the same cuts give

$$
        \|[R,\widehat U]_{\rm add}\|_2+
        \|[Q,U]_{\rm add}\|_2+\|[E_h,U]_{\rm add}\|_2
                               \le e^{-\mathcal L_{1.64}}\sqrt d .
$$

**Proof.**
Both partial traces of $\mathcal T$ are $I$ by the form of the conjugation. Thus $R\le3\Lambda\mathcal T$ gives the rank and marginal bounds. The other two operator estimates follow directly by the thresholds.

Here is the choice ensuring uniformity. Put $\epsilon=e^{-\mathcal L_{1.68}}$. At most $4\Lambda d$ eigenvalues of $\mathcal T$ are within $\sqrt\epsilon$ of the interval for $u$, by trace. Pick $u$ by averaging so at most $24\Lambda^2\sqrt\epsilon\,d$ eigenvalues are within $\sqrt\epsilon$ of $u$. In a spectral basis the squared norm of $[R,\widehat U]_{\rm add}$ is bounded by

$$
                     48\Lambda^2\sqrt\epsilon\,d+\epsilon d .
$$

Indeed the entries with a near row or column use the unit norm of each row or column. At all other entries across the cut divide the commutator entry for $\mathcal T$ by an eigenvalue difference of magnitude at least $\sqrt\epsilon$.

Put $R'=\widehat U R\widehat U^*$. Partial trace contracts the trace norm of a self-adjoint operator by decomposing it into its positive and negative parts. Since the difference has rank at most $2\beta d$,

$$
 \|Q-UQU^*\|_2^2\le 2\beta\|\operatorname{Tr}_2(R-R')\|_1
                  \le 2\beta\sqrt{2\beta d}\,\|R-R'\|_2 .
$$

Both commutators are then at most $\epsilon_1\sqrt d$ for $\epsilon_1=e^{-\mathcal L_{1.66}}$. Average over the interval for $\sigma$ to keep at most $2\Lambda\sqrt{\epsilon_1}d$ eigenvalues within $\sqrt{\epsilon_1}$ of it.

The entry estimate for the second cut is $4\Lambda\sqrt{\epsilon_1}d+\epsilon_1d$ for the squared norm of the commutator. These estimates imply the assertion since $\log\Lambda=\mathcal L_{1.5}$ and the scales satisfy [comparisons](../19_caps/1_windows.md#19_caps/1_windows::lem::comparisons). $\blacksquare$

---

<a id="20_measurements/4_measurements::def::shifts"></a>`def::shifts` << [def::measurement](#20_measurements/4_measurements::def::measurement)

**Definition (A distribution for testing the high subspace).**
For cuts $R,Q,E_h,F$ as above, a distribution on unitary matrices $U$ is used with the following two requirements.

* For every point of its support,

  $$
         \|[R,\widehat U]_{\rm add}\|_2+\|[E_h,U]_{\rm add}\|_2
                                   \le e^{-\mathcal L_{1.64}}\sqrt d .
  $$

* For any event of mass at least $1/2$ in the sampling space, and any finite nonempty family of labels with values $y\in V_\rho$, one can keep labels at log loss $O(f e^{-C_hW}+1)$, find a common unitary $U_0$, and select a unitary $U_y$ in the event for each retained label such that $\|U_0\pi(y)-U_y\|_2\le e^{-90Z_*}\sqrt d$.

---

<a id="20_measurements/4_measurements::lem::shifts"></a>`lem::shifts` << [def::measurement](#20_measurements/4_measurements::def::measurement), [def::shifts](#20_measurements/4_measurements::def::shifts)

**Lemma (One distribution and uniform restrictions).**
For any $\mathcal T^0$ the cuts of [cuts](#20_measurements/4_measurements::lem::cuts) admit a distribution for testing the high subspace. Moreover, for any nonempty finite family of labels with values $x\in V_\rho$, one can keep labels at log loss $O(f e^{-C_hW}+1)$ so that

$$
       \|[\mathcal T,\widehat U]_{\rm add}\|_2
                          \le e^{-\mathcal L_{1.68}}\sqrt d
$$

whenever $\|U-\pi(x^{-1}y)\|_2\le e^{-70Z_*}\sqrt d$ for two retained labels and $U$ is unitary.

**Proof.**
On the space of operators on $\mathscr H$ let $V_g$ be conjugation by $\widehat{\pi(g)}$. The product $G$ is symmetric in law under inversion, so $\mathcal T$ is the average of the products of $N$ independent differences $V_g^*V_h$ acting on $\mathcal T^0$. By [sampling](1_translates.md#20_measurements/1_translates::lem::sampling) and $\|\mathcal T^0\|_2^2\le d$,

$$
     \mathbb E_{g,h\sim\mu_j}\|(V_g^*V_h-I)\mathcal T\|_2^2
                                             \le2d/(2N+1).
$$

Fix $g_0$ for which a set $B$ of $h$ of mass at least $1/2$ has the norm on the left at most $e^{-\mathcal L_{1.7}}\sqrt d$. This is possible by the bound on the second moment and the size of $N$. Take $U=\pi(g_0)^*\pi(h)$ with $h$ conditioned on $B$. The first requirement follows from [cuts](#20_measurements/4_measurements::lem::cuts).

Every event of conditional probability at least half has original probability at least $1/4$. Apply [translate](1_translates.md#20_measurements/1_translates::lem::translate) with [local_law](1_translates.md#20_measurements/1_translates::lem::local_law) to the corresponding values of $h$, obtaining a left translator $z_0$. For each retained $y$ take $h=z_0y$ and $U_0=\pi(g_0)^*\pi(z_0)$. Local multiplication gives the second requirement.

Applying this argument with the whole event to a family of labels gives a common left translator. Differences of the corresponding unitaries have tensor commutator norm at most $2e^{-\mathcal L_{1.7}}\sqrt d$ and are within Hilbert–Schmidt distance $\varepsilon\sqrt d$ of the model differences. Since $0\le\mathcal T^2\le\mathcal T$ and both partial traces of $\mathcal T$ are $I$, [tensor](3_derivative.md#20_measurements/3_derivative::lem::tensor) shows that moving the unitary by at most $2e^{-70Z_*}\sqrt d$ costs at most $8e^{-70Z_*}\sqrt d$. This proves the uniform restriction. $\blacksquare$
