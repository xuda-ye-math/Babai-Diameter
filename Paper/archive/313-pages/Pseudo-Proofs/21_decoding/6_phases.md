---
namespace: 21_decoding/6_phases
imports:
  - 2_covariance.md
  - 3_decoding.md
  - 5_width.md
  - ../19_caps/1_windows.md
  - ../19_caps/3_subgaussian.md
  - ../20_measurements/4_measurements.md
  - ../20_measurements/5_phase_samples.md
---

# The joint measurement on a single commuting set

---

<a id="21_decoding/6_phases::def::output"></a>`def::output` << [19_caps/1_windows::def::activity](../19_caps/1_windows.md#19_caps/1_windows::def::activity), [20_measurements/4_measurements::def::measurement](../20_measurements/4_measurements.md#20_measurements/4_measurements::def::measurement), [20_measurements/4_measurements::def::shifts](../20_measurements/4_measurements.md#20_measurements/4_measurements::def::shifts), [21_decoding/5_width::def::factors](5_width.md#21_decoding/5_width::def::factors)

**Definition (Joint phase and column data).**
Under centralizer activity use a set $B$ containing $1$ and a test set $U_{\rm test}\subseteq B^+$ such that

$$
 h(B)\ge(1-o(1))b,\qquad h(U_{\rm test})\ge b-h_*,\qquad
                  B\cup\partial B\subseteq\partial B^+ .
$$

Put $\mathcal D=\partial B\cup\partial U_{\rm test}$. This is a symmetric commuting set in $\mathcal D^+$ and $\pi(\mathcal D)$ is diagonal in the original basis. Use the following additional data.

* There are mutually orthogonal coordinate lines with projections $P_a$ and sum $\Pi$. Outside a set of at most $d e^{-35W}$ exceptional coordinates, every pair of coordinates in $\Pi$ and $I-\Pi$ respectively has diagonal phases differing by at least $e^{-50W}$ in some $\pi(z)$ for $z$ in a single set $\mathcal Z\subseteq\partial U_{\rm test}$ of size at most $e^{O(W)}$.
* A measurement has cuts $R,Q,E_h,F$ satisfying [cuts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::cuts) and a distribution for testing the high subspace. There is a decomposition

  $$
    \begin{gathered}
       \Pi=V+B'+Z,\qquad V=V\Pi,\quad B'=\sum_a B'_a,\quad B'_a=B'P_a,\\
       \|V\|\le e^{100 W},\qquad \|B'\|+\|Z\|\le e^{\mathcal L_{1.49}},
                  \qquad \|Z\|_1\le d e^{-90W}.
    \end{gathered}
  $$

  The assertion of [width](5_width.md#21_decoding/5_width::prop::width) holds for $B'_a$ on these lines.
* For every $u\in\mathcal D$ and $p_0\in\partial B$,

  $$
     \begin{gathered}
       \|[R,\widehat{\pi(u)}]_{\rm add}\|_2+
           \sum_{T_1\in\{V,B',Z,E_h\}}\|[T_1,\pi(u)]_{\rm add}\|_2
                                \le e^{-\mathcal L_{1.59}}\sqrt d,\\
       \|(\pi(p_0)-I)(I-\Pi)\|_2\le\sqrt{\gamma d}/100,\qquad
         \|FV(\pi(p_0)-I)\|_2\le e^{-100W}\sqrt d .
     \end{gathered}
  $$

---

<a id="21_decoding/6_phases::prop::joint"></a>`prop::joint` << [19_caps/1_windows::def::activity](../19_caps/1_windows.md#19_caps/1_windows::def::activity), [def::output](#21_decoding/6_phases::def::output)

**Proposition (One choice of measurement and test set).**
Every short model with centralizer activity admits joint phase and column data.

**Proof.**
Use [select](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::select) and then [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare) with a sufficiently large fixed $C'$. The constants $C_h,C_{\rm rec},C_\theta,C_\alpha$ can be taken in the order specified in [parameters](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::parameters), [prefixes](2_covariance.md#21_decoding/2_covariance::def::prefixes) and [procedure](3_decoding.md#21_decoding/3_decoding::def::procedure). In particular the matching constant $L_0$ on the original $\Psi$ was fixed before $C'$. Use [concentration](3_decoding.md#21_decoding/3_decoding::prop::concentration) to choose $\mathcal A_0$ and the measurement. Put $B=x_0^{-1}\mathcal A_0$ for any $x_0\in\mathcal A_0$. Thus $1\in B$, $\partial B=\partial\mathcal A_0$ and $h(B)\ge(1-o(1))b$ since $nb/f\to\infty$.

Apply [shifts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::shifts) for this measurement to $\Psi_1$, obtaining $U_{\rm test}\subseteq\Psi_1$ with additional log loss $O(f e^{-C_hW}+1)$. This gives $h(U_{\rm test})\ge b-h_*$. Its group differences under the model have the commutator bounds of [cuts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::cuts). The differences from $\partial B$ have the corresponding estimates by [concentration](3_decoding.md#21_decoding/3_decoding::prop::concentration), which also supplies the $FV$ bound. The $I-\Pi$ bound holds by [select](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::select). On both families of differences the bounds for $V,B',Z$ follow from [commute](5_width.md#21_decoding/5_width::lem::commute). The decomposition, operator bounds and trace norm bound are given by [truncate](5_width.md#21_decoding/5_width::lem::truncate) with $D_*=e^{100W}$, and the required restriction estimate is [width](5_width.md#21_decoding/5_width::prop::width).

It remains to separate the two parts of the coordinates with model matrices of group differences. The log loss from $\Psi$ to $U_{\rm test}$ is at most $d e^{-(C'-1)W}$. By [moments](../19_caps/3_subgaussian.md#19_caps/3_subgaussian::lem::moments),

$$
       \sum_i|\mathbb E_{U_{\rm test}}\chi_i-\mathbb E_\Psi\chi_i|^2
                        \le4L_0 d e^{-(C'-1)W}.
$$

Choose $C'$ large enough that outside $d e^{-40W}$ indices the means differ by at most $e^{-41W}$. Also exclude the coordinates within $e^{-40W}$ of the variance threshold in [select](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::select). For remaining indices on opposite sides the squared moduli of the new means differ by at least $e^{-40W}$.

Fix $y\in U_{\rm test}$ and put $\chi_i'=\bar\chi_i(y)\chi_i$. For each such pair $i,j$, the expectation of $|\chi_i'-\chi_j'|$ is at least $e^{-40W}/2$ by comparing the moduli of the means. A uniform draw thus gives distance at least $2e^{-50W}$ with probability at least $e^{-40W}/8$.

With $\lceil e^{41W}\rceil$ independent draws the chance of missing any of at most $d^2$ pairs is $o(1)$ since $\log d\le2K$. Fix successful draws and take $\mathcal Z$ to consist of the resulting $y^{-1}x$. The diagonal matrices $\pi(y)^*\pi(x)$ and $\pi(y^{-1}x)$ differ by at most $\varepsilon\sqrt d$ in Hilbert–Schmidt norm. For all draws together at most

$$
           \lceil e^{41W}\rceil e^{102W}\varepsilon^2 d
$$

coordinates exhibit a change greater than $e^{-51W}$. Include these in the exceptions. Their combined count with both previous exceptions is below $d e^{-35W}$, proving the required separation. $\blacksquare$
