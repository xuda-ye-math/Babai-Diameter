---
namespace: 28_small/5_step
imports:
  - 1_window.md
  - 4_transition.md
  - ../13_moments/1_tests.md
  - ../13_moments/3_detection.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/5_perfect.md
  - ../26_ranks/7_trials.md
  - ../27_compression/1_low.md
---

# Finding a step at small initial volume

On a pair of radii with nearly equal log volumes, either many labels are low or a high label has many commuting labels. The second conclusion uses one coordinate selected by the projection argument. Its model is available even if that coordinate has small diameter relative to the slow threshold.

---

<a id="28_small/5_step::lem::high"></a>`lem::high` << [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [28_small/1_window::def::parameters](1_window.md#28_small/1_window::def::parameters), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action)

**Lemma (Detection on a short interval).**
In a small range trial with $\log|\Sigma^U|\le2f$, one has $f\gg K^{2\mu}$. For some integer $v\ge1$ with $2v\le L_0$, at least one of the following holds.

* The set of low labels in $\Sigma^v$ has log size at least $f/20$.
* Some high $x_*\in\Sigma^v$ satisfies $\log|C_A(x_*)\cap\Sigma^v|>f K^{-\theta}$.

**Proof.**

1. **A short interval.** Use [ordinary](4_transition.md#28_small/4_transition::thm::ordinary) for the lower bound, since $Q_0<M<U$. Write $a=\lceil K^6\rceil$, $b=\lceil K^\theta\rceil$. Among consecutive powers from $1$ to $a^b$ choose $u,v=au$ minimizing the ratio of the log sizes of the corresponding word balls in $\Sigma$. We have $2a^b\le L_0$ because $\theta<\chi$. The product of the ratios is at most $2$, so

   $$
                     f_*=\log|\Sigma^u|\ge f,\qquad
                     \log|\Sigma^v|\le2^{1/b}f_*=(1+o(1))f_*.
   $$

2. **A coordinate with many values.** Suppose both alternatives fail. The set $\mathcal D$ of low labels in $\Sigma^v$ contains $1$ and has log size below $f/20$. All other labels there have centralizer intersection with $\Sigma^v$ of log size at most $fK^{-\theta}=o(f_*)$. Apply [projection](../13_moments/3_detection.md#13_moments/3_detection::lem::projection) to $A=\prod_i T_i$ with its $\Sigma$-balls, radii $u,v/2,v$ and exceptional set $\mathcal D$. Indeed $v/2\ge3u$, and the required centralizer intersections are subsets of those just bounded. Some coordinate $i$ satisfies

   $$
          \ker\operatorname{pr}_i\cap\Sigma^{\lfloor v/2\rfloor}
                            \subseteq\mathcal D,\qquad
          \log|\operatorname{pr}_i\Sigma^u|\ge 3f_*/4 .
   $$

3. **Moment test.** Take the separated model of [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows) at radius $X$ on this selected $T_i$ in the letters $J_i$. The small range gives this for every selected coordinate. Since the old action is inner, $\Omega_i\subseteq J_i$. Write $d$ for the dimension and $W=\log(2d)=O(K^{\alpha_0})$. We have $2u\le X$, so separation on differences of the projected set gives $f_*\ll d^2$ by packing operator balls. In particular $W\to\infty$, and

   $$
      W^2=o(f_*),\qquad uW^6<v/2,\qquad X^{-1000}\le e^{-100W}.
   $$

   Here the first estimate uses $\alpha_0<\mu$ and the second uses $\alpha_0<1$.

   Pull the model back by $\operatorname{pr}_i$ to the increasing balls $\mathcal V_z=\Sigma^{\lfloor uz\rfloor}$ up to $z=W^6$. Put $\mathcal N=\mathcal D\cap\mathcal V_{W^6}$. The kernel containment gives the fixed trace gap outside $\mathcal N$ throughout this domain. The log volume there is $(1+o(1))f_*$ and $\log|\mathcal N|\le f_*/20$. Each element outside the exceptional set has centralizer intersection with $\mathcal V_{W^6}$ of log size at most $f K^{-\theta}=o(f_*/W)$ since $\alpha_0<\theta$. This verifies the [screen](../13_moments/1_tests.md#13_moments/1_tests::as::screen) with initial log volume $f_*$. Part 2 of [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection) gives a contradiction. $\blacksquare$

---

<a id="28_small/5_step::thm::small_step"></a>`thm::small_step` << [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [28_small/1_window::def::parameters](1_window.md#28_small/1_window::def::parameters), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Theorem (A step in the small range).**
In a trial with $k\le K^{\alpha_0}$ and $\log|\Sigma^U|\le2f$ there is a step. We may take $Z\subseteq Y^{L_0^7}$, and in the high case $x\in Y^{L_0}$.

**Proof.**
Choose $v$ by [high](#28_small/5_step::lem::high). We will apply [ordinary](4_transition.md#28_small/4_transition::thm::ordinary) to a sample $Z_*\subseteq\Sigma^{L_0}$ with $\log|Z_*|\ge f K^{-\theta}$. Indeed $Y\subseteq B_{X^{F-4}}$, $f\ge he^{-L_-}$ and $Q_0\le U$. The resulting generators and subgroup have the required inner action, $f'\ge f K^{-\nu}\ge f K^{-20}$ and $Z\subseteq Y^{L_0^7}\subseteq Y^U$. The old labels of $H$ are inner because those of $\Gamma$ are.

1. **High label.** If the high label exists, take $Z_*=C_A(x_*)\cap\Sigma^v$ and $x$ any lift of $x_*$ in $Y^v$. Its rank value is high by the dependence on short labels. The old labels of the entire group generated by the chosen lifts of $Z_*$ commute with $x_*$. In particular this holds for $Z$. Both $x$ and $Z$ have parent length at most $X^F\le DX^{-7R}/4$ by [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size). Hence [commute](../25_comparison/5_perfect.md#25_comparison/5_perfect::cor::commute) gives $[x,H]\le C_\Gamma(P_\Gamma)$.

2. **Low labels.** Otherwise the low set $\mathcal D\subseteq \Sigma^v$ is in $C_{L'}$ since $v<L'$ and the action is inner. We have $f\to\infty$. Apply [low](../27_compression/1_low.md#27_compression/1_low::lem::low) to obtain $\mathcal D'\subseteq\mathcal D$ with log size at least $f/40$. Take

   $$
                           Z_*=(\mathcal D')^{-1}\mathcal D'.
   $$

   This symmetric set containing $1$ lies in $\Sigma^{2v}\subseteq\Sigma^{L_0}$ and has log size at least $f/40\ge f K^{-\theta}$. For the lifts and $U'$ in the restriction theorem, $\alpha_\Gamma(U')=Z_*$. Hence the labels of $Z^M$ lie in $Z_*^{M L_0^6}$ with $M L_0^6\le\mathcal M$. The words themselves lie in $Y^{M L_0^7}\subseteq Y^U$. The compression bound with identity conjugators therefore gives $\ell(z)\le\kappa\rho/8$ on all of $Z^M$. This is a low step. $\blacksquare$
