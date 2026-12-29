---
namespace: 13_charges/3_powers
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../8_moments/1_tests.md
  - ../8_moments/3_detection.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/1_generation.md
  - ../11_residuals/2_quotients.md
  - 1_channels.md
  - 2_labels.md
---

# Powers in the centralizer of a table

Each position supplies a table in a quotient and a family of distinct elements that commute with the entire table. We use the volume and centralizer bounds on one system of balls at that position to choose the conjugators and a single state for all the required coefficients. The matrices used to compare positions stay on the original space.

---

<a id="13_charges/3_powers::def::family"></a>`def::family` << [11_residuals/1_generation::def::residual](../11_residuals/1_generation.md#11_residuals/1_generation::def::residual), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Definition (A family for a table).**
Take admissible data $U\le H$, $D=\mathcal P(H)$, $N=C_H(D)$, $q:H\to Q=H/N$. Let $T\subseteq Q$ be the table used to form the full inverse image $q^{-1}(\langle T\rangle)$. For an integer $k\ge2$ take increasing balls $(V_t)_{t>0}$ in $Q$ and write

$$
 w=10\log k,\qquad F=h(V_1),\qquad
 \Gamma=\max_{1\ne z\in V_{w^6}} h(C_Q(z)\cap V_{w^6}).
$$

An empty maximum is zero. A family consists of $k$ distinct elements $\bar x_a\in V_{1/10}$ such that

$$
 T\subseteq\bigcap_{a=1}^k C_Q(\bar x_a),\qquad
 V_{w^6}\subseteq q(H\cap B_{P^{100}}),\qquad
 h(V_{1/10})>\Gamma+4\log k.
$$

In particular the element conditions hold for $1,x,\ldots,x^{k-1}$ if $x\in V_{1/(10k)}$, $\operatorname{ord}(x)\ge k$ and $T\subseteq C_Q(x)$. Indeed products of at most $k$ copies lie in $V_{1/10}$, and no positive difference of two exponents reaches the order. This allows $\operatorname{ord}(x)=k$. One may also check membership of the powers in $V_{1/10}$ directly. The inclusion and size conditions on the balls are still required.

---

<a id="13_charges/3_powers::lem::supply"></a>`lem::supply` << [def::family](#13_charges/3_powers::def::family), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [13_charges/2_labels::def::coherent](2_labels.md#13_charges/2_labels::def::coherent), [13_charges/1_channels::def::products](1_channels.md#13_charges/1_channels::def::products), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Simultaneous coefficients on the original space).**
Along a sequence of families assume

$$
     k\to\infty,\qquad k=P^{o(1)},\qquad
     w^2+w\Gamma=o(F),\qquad h(V_{w^6})=F+o(F).
$$

For all sufficiently large indices take any representatives $x_a\in H\cap B_{P^{100}}$ of the labels. With the state $\rho$ of [ensemble](../11_residuals/2_quotients.md#11_residuals/2_quotients::lem::ensemble), one can choose $k$ conjugators $y_e\in H\cap B_{P^{100}}$, a state $\sigma$ on the original matrix space and a matrix $E\succeq0$ such that

$$
 \begin{gathered}
   \sigma\preceq C\rho+E,\qquad \operatorname{tr}E\le C d^{-4},\\
   |\operatorname{tr}(\sigma W_{e,ba}^*W_{e',ba})|\le1/k
                         \quad(a\ne b,\ e\ne e').
 \end{gathered}
$$

Here $C\ge1$ is absolute. Take $X_a=\pi_*(x_a)$, $Y_e=\pi_*(y_e)$ and form the matrices as in [coherent](2_labels.md#13_charges/2_labels::def::coherent). This assertion at a single position requires no conditions involving other groups $H_i$.

**Proof.**

1. **A state on the quotient.** For this $\rho$ use the direct sum $\tau=\bigoplus_j\tau_j$ and the isometries $I_j$ in [quotient_model](../11_residuals/2_quotients.md#11_residuals/2_quotients::prop::quotient_model). Its dimension is $p$ with $|p-d^6|\le d^2$ and its absolute trace gap is at least $\gamma_*/4$. Its domain $q(H\cap B_{u_0})$ contains $V_{w^6}$ since $u_0=P^{100000}$. Use this direct sum with its specified embeddings throughout.

   In [screen](../8_moments/1_tests.md#8_moments/1_tests::as::screen) take $H$ there equal to $F$ here, $n=\lceil w^2\rceil$, $L=w^6$ and $a_0=p$. We have $w\to\infty$ so $L\ge20n^2$ eventually. Since $w^2=o(F)$ we have $F\to\infty$, and the volume conditions follow from the hypotheses. The operator norm error is at most $P^{-20000}\le e^{-100w}$ since $w=o(\log P)$. This bounds the error on every unit matrix vector after application of a contraction as required there.

   The uniform state $I/p$ satisfies $p\|I/p\|=1$ and has the stated absolute gap on $V_2\setminus\{1\}$. The centralizer bound on the full ball $\Gamma=o(F/w)$ implies [fibers](../8_moments/1_tests.md#8_moments/1_tests::as::fibers) and the additional centralizer hypothesis in part 1 of [detection](../8_moments/3_detection.md#8_moments/3_detection::thm::detection). That part gives one state $\omega$ on the sum with

   $$
        p\|\omega\|\le C_0,\qquad
        |\operatorname{tr}(\omega\tau(z))|\le2e^{-w}=2k^{-10}
                            \quad(1\ne z\in V_2),
   $$

   for an absolute $C_0\ge1$ since the gap is fixed.

2. **Choosing the conjugators.** For each ordered pair $a\ne b$ put $v_{ba}=\bar x_b^{-1}\bar x_a\in V_{1/5}\setminus\{1\}$. Choose $\bar y_e\in V_{1/10}$ successively, requiring that for every such pair the values $\bar y_e^{-1}v_{ba}\bar y_e$ be distinct as $e$ varies. For a previously chosen $\bar y_{e'}$, equality of its value with that for a candidate $\bar y$ implies

   $$
          \bar y\bar y_{e'}^{-1}
                     \in C_Q(v_{ba})\cap V_{1/5}.
   $$

   The map from $\bar y$ to this difference is injective. Since $1/5\le w^6$, each equality excludes at most $\exp(\Gamma)$ candidates. With fewer than $k$ previous choices and $k(k-1)$ ordered pairs, there are fewer than $k^3\exp(\Gamma)$ exclusions in total. By [family](#13_charges/3_powers::def::family) the pool has more than $k^4\exp(\Gamma)$ elements. Thus we can choose all $k$ conjugators and take representatives $y_e$ of the prescribed length.

3. **Transfer and word order.** Put $\sigma=\sum_j I_j\omega_{jj} I_j^*$ using the diagonal blocks of $\omega$. By [embed](../11_residuals/2_quotients.md#11_residuals/2_quotients::lem::embed) this is a state and the first bounds hold with $C=2C_0$, including when the isometry ranges overlap.

   The map $Z\mapsto Z^\#$ is multiplicative on unitaries by [products](1_channels.md#13_charges/1_channels::def::products). Using the exact inverse rule of the original model<sup>[ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient)</sup> and cancelling $Y_eY_e^*$ gives

   $$
      W_{e,ba}
       =(Y_e^* X_b^* X_a Y_e)^\#
       = L_{y_e^{-1}} L_{x_b^{-1}} L_{x_a} L_{y_e}.
   $$

   Thus $W_{e,ba}^*W_{e',ba}$ is the product for eight letters in the order indicated by the quotient word

   $$
     z=\bar y_e^{-1}\bar x_a^{-1}\bar x_b\bar y_e\,
                \bar y_{e'}^{-1}\bar x_b^{-1}\bar x_a\bar y_{e'}
       =(\bar y_e^{-1}v_{ba}\bar y_e)^{-1}
                     (\bar y_{e'}^{-1}v_{ba}\bar y_{e'}).
   $$

   Each original letter has length at most $P^{100}$ and every quotient prefix belongs to $V_{4/5}\subseteq q(H\cap B_{u_0})$ by the ball rule<sup>[balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)</sup>. For $a\ne b$ and $e\ne e'$ we have $1\ne z\in V_2$. The word estimate of [embed](../11_residuals/2_quotients.md#11_residuals/2_quotients::lem::embed) now gives

   $$
     |\operatorname{tr}(\sigma W_{e,ba}^*W_{e',ba})|
           \le2k^{-10}+16P^{-20000}\le1/k
   $$

   eventually since $k\to\infty$ and $k=P^{o(1)}$. This estimate uses the intertwining on the individual blocks. The trace of $E$ enters only through the domination of $\sigma$. $\blacksquare$

---

<a id="13_charges/3_powers::prop::powers"></a>`prop::powers` << [def::family](#13_charges/3_powers::def::family), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [11_residuals/1_generation::def::residual](../11_residuals/1_generation.md#11_residuals/1_generation::def::residual), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Proposition (Total logarithmic size of the families).**
Use the same original model throughout. At each index take an arbitrary ordered list of $s=O(W)$ families<sup>[family](#13_charges/3_powers::def::family)</sup> with data indexed by $i$, and require

$$
                H_{i+1}\le q_i^{-1}(\langle T_i\rangle)
                          \quad(1\le i<s).
$$

On indices with nonempty lists suppose

$$
 \begin{gathered}
     \min_{i\le s} k_i\longrightarrow\infty,\qquad
     \max_{i\le s} k_i=P^{o(1)},\\
     w_i^2+w_i\Gamma_i=o(F_i),\qquad
     h(V_{i,w_i^6})=F_i+o(F_i)
                       \quad\text{uniformly for }i\le s .
 \end{gathered}
$$

Then for all sufficiently large indices,

$$
                      \sum_{i=1}^s\log k_i=O(W).
$$

This includes families of powers of a single element at each position. The containment of the next subgroup allows intermediate subgroups to be skipped.

**Proof.**

1. **The two commutation conditions.** Discard empty lists, for which the assertion is immediate. Fix the entire list before any products are sampled. Choose representatives $x_{ia}\in H_i\cap B_{P^{100}}$ as allowed by [family](#13_charges/3_powers::def::family). For each $i<s$ every element of the actual table $T_i$ commutes with every $\bar x_{ia}$, hence so does its generated subgroup. Pulling back gives

   $$
      [x_{ia},q_i^{-1}(\langle T_i\rangle)]\subseteq N_i,\qquad
      [x_{ia},H_{i+1}]\subseteq N_i .
   $$

   For the last position set $H_{s+1}=1$ for this comparison only. The groups are nested, so for $j<i$ we have $H_i\le H_{j+1}$ and $D_i\le D_j$ by [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality). We know $[x_{ja},D_i]\subseteq N_j$. The group $D_i$ is perfect, so [centralizers](../11_residuals/1_generation.md#11_residuals/1_generation::lem::centralizers) in $H_j$ gives $[x_{ja},D_i]=1$. Thus the earlier labels commute with the later residuals in the original group. The suffix comparison also has the full relation modulo $N_i$ with $H_{i+1}$.

2. **States and uniform estimates.** At each position [ensemble](../11_residuals/2_quotients.md#11_residuals/2_quotients::lem::ensemble) supplies $\rho_i$ from elements of $D_i$ of original length at most $P^{600000}$. Its conjugation error at lengths up to $P^{112}$ in $H_i$ is at most $P^{-300000}\le P^{-50}$, since $P^{112}<3u_0$. Choose the conjugators and $\sigma_i$ by [supply](#13_charges/3_powers::lem::supply) using this same $\rho_i$.

   These conclusions hold simultaneously for all positions eventually. Indeed, if the assertion failed on a sequence of lists, one could select a failing position on each of those lists. The uniform hypotheses would then give a sequence satisfying every limit in [supply](#13_charges/3_powers::lem::supply), a contradiction. The constant $C$ depends only on the common absolute gap and $\max_i\operatorname{tr}E_i\le Cd^{-4}=o(1)$ since $d\ge W^{10}$.

3. **Summation.** All data now satisfy [ordered](2_labels.md#13_charges/2_labels::as::ordered). The independent products use the same original $d$-dimensional space even though the dimensions of the quotient models may vary. By [labels](2_labels.md#13_charges/2_labels::prop::labels),

   $$
            \sum_{i=1}^s\log k_i\le80C\log d
                \le160C W\log 2 ,
   $$

   using $d\le Y^2$ and $Y=2^W$ from the original scale<sup>[ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)</sup>. This proves the assertion. $\blacksquare$
