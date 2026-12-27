---
namespace: 15_descent/6_rescaling
imports:
  - ../12_coordinates/2_sections.md
  - ../14_extremum/2_budget.md
  - ../14_extremum/3_models.md
  - ../14_extremum/4_records.md
  - 1_data.md
  - 3_balls.md
  - 5_step.md
---

# Repeated changes of scale at small initial volume

Suppose $k\le\lambda^{110}$. A batch retains upper bounds on the ranks of short words. At its end [release](3_balls.md#15_descent/3_balls::lem::release) gives an upper bound on the sum $N$ of cubes of dimensions. This last bound survives arbitrary enlargements of the letters of the same group.

---

<a id="15_descent/6_rescaling::lem::batch_step"></a>`lem::batch_step` << [15_descent/3_balls::def::batch](3_balls.md#15_descent/3_balls::def::batch), [15_descent/5_step::def::stage](5_step.md#15_descent/5_step::def::stage), [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action)

**Lemma (One batch).**
Start a batch satisfying the volume condition of [batch](3_balls.md#15_descent/3_balls::def::batch) with at least one selected factor. Assume enough remaining length for words of length $\exp(K^{.7})$ in the starting letters to lie in $V_X$. Subject to $f\ge h\exp(-L_k/2)$ on prefixes, a batch can be completed with

$$
        N_{\rm end}\le\lambda^{-1100}N_b,\qquad
        f>K^{1.3}\quad\text{throughout}.
$$

The log of the multiplier in the length of the letters is at most $K^{.7}$. The cumulative losses in $\log f$ are at most $C(\log\lambda)^2$ also up to any intermediate point. The constant is independent of $a,c$.

**Proof.**
Use the following levels, descending from $j=J$ to $0$,

$$
    J=\left\lceil\frac{2300\log\lambda}{\log 2}\right\rceil,\qquad
    R_j=N_b 2^{j-J},\qquad
    M_j=\left\lceil\exp(K^{.45}\lambda^{10j})\right\rceil.
$$

At $j=J$ the bound $\ell\le R_J=N_b$ holds at every length. At level $j>0$ start with $\ell\le R_j$ on $C_{M_j}$ and use [stage](5_step.md#15_descent/5_step::def::stage) with $\rho=R_j$, $r=R_{j-1}$ and $M=M_{j-1}$. Since $N$ is nonincreasing and $R_j\ge N_b\lambda^{-2400}$, the rank requirement $\sigma_0 R_j\ge NK^{-12}$ holds.

By [cost](5_step.md#15_descent/5_step::cor::cost) the loss in $\log f$ over any prefix of all $J$ stages is

$$
        O(J(1+\sigma_0^{-1})\log k)=O((\log\lambda)^2)=o(\lambda).
$$

In particular $f\ge f_b K^{-.02}$ even at an intermediate alphabet. Since $f_b>K^{1.35}$ by [batch_bounds](3_balls.md#15_descent/3_balls::lem::batch_bounds), we have $f>K^{1.3}$. These size estimates apply as far as the first possible failure of a batch condition, since the loss for a step follows from data at its start. For a restart, the intermediate lower bound is obtained before using the new coset estimate.

By [factor_through](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::factor_through) every later full image is a homomorphic image of a subgroup of the starting full image. Thus while letters have length at most $\exp(K^{.7})$ the log size of each image is at most $K^{.1} f_b$ by the start condition. Each growth step increases $\log f$ by at least $\log 2$, so at most $O(\lambda)$ growth steps can occur in the entire batch. There are $O(1)$ other operations per stage.

To see that length cannot end the construction first, consider a prefix and allow one further operation. The count just obtained for each stage is $O(\lambda)$ even with this addition. With $U=M_{j-1}^{C_U}$,

$$
       M_{j-1}(2U)^{O(\lambda)}<M_j,\qquad
       \log M_J=K^{.45+o(1)} .
$$

The first inequality follows from the ratio $\sim\lambda^{10}$ of consecutive logarithms. It supplies the radius condition of [cost](5_step.md#15_descent/5_step::cor::cost). Multiplying the bounds on the actual letter multipliers telescopes to at most $M_J/M_0$ over all stages. This also covers all intermediate letters, hence the bound $\exp(K^{.7})$ cannot fail. Since the number of operations is bounded, all stages finish.

At the end $\ell\le R_0$ on $C_{M_0}$ and $M_0\ge mL_0^2$. By [release](3_balls.md#15_descent/3_balls::lem::release),

$$
                  N_{\rm end}\le2\lambda^{1100}N_b 2^{-J}
                                      \le\lambda^{-1100}N_b .
$$

All bounds on losses used only the fixed $\sigma_0$, the numerical exponents and the absolute constant of [cost](5_step.md#15_descent/5_step::cor::cost). $\blacksquare$

---

<a id="15_descent/6_rescaling::prop::small_range"></a>`prop::small_range` << [14_extremum/2_budget::as::counterexample](../14_extremum/2_budget.md#14_extremum/2_budget::as::counterexample), [14_extremum/3_models::def::scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales), [15_descent/3_balls::def::batch](3_balls.md#15_descent/3_balls::def::batch), [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range)

**Proposition (Exclusion of the smaller range).**
For sufficiently small fixed $c>0$ and then sufficiently large $a$, the sequence of violations cannot have $k\le\lambda^{110}$ infinitely often.

**Proof.**
Start with $\Gamma=P$ and $Y=S$. The single action is faithful, so $N=n^3$ and $f=h>K^{1.9}$ by [initial](../14_extremum/3_models.md#14_extremum/3_models::cor::initial). At a batch boundary check the condition $\log|\Sigma^{Q_b}|\le K^{.1}f$ of [batch](3_balls.md#15_descent/3_balls::def::batch). If it fails, replace $Y$ by $Y^{Q_b}$ in the same group and repeat the check. This rescaling increases $\log f$ by at least $.1\lambda$ and leaves $N$ unchanged. Once the check passes, use [batch_step](#15_descent/6_rescaling::lem::batch_step) and return to the boundary.

Throughout any valid prefix $f>0$, so there is a selected factor and [geometry](../14_extremum/2_budget.md#14_extremum/2_budget::lem::geometry) gives $N\ge n^3\exp(-6w)$. Stop provisionally after

$$
            B_* = 2+\left\lfloor\frac{6w}{1100\log\lambda}\right\rfloor
$$

batches. This is more than sufficient to violate that lower bound. The cumulative decrease of $\log f$ due to all batch operations up to any point, including an unfinished batch, is at most

$$
        C\big((\log\lambda)^2+c\lambda\log\lambda\big)<L_k/4
$$

for $c$ sufficiently small, since $C$ is independent of $a,c$ and $L_k\ge\lambda\log\lambda$. This verifies the remaining prefix condition $f\ge h\exp(-L_k/2)$, including every intermediate alphabet and the result of the next operation. The other requirement $f\ge K^{1.25}$ holds initially, increases upon rescaling and follows within each batch from its starting volume and the batch estimate.

For the length bound, stop also at the first $\lceil C_8\log\lambda\rceil$ rescalings, with $C_8>100(1+C)$ fixed. Even counting this many rescalings and the full allowance of every batch, the log of the total length multiplier is at most

$$
     B_* K^{.7}+\lceil C_8\log\lambda\rceil\log Q_b
               =O(\lambda K^{.7}+K\lambda^{-1/5}\log\lambda)=o(K).
$$

Hence all letters lie in $V_X$. At the corresponding radius $s$ in the original generators, use [compare](../14_extremum/2_budget.md#14_extremum/2_budget::lem::compare) and $L_k=O(\lambda^{1.111})$ from $110\cdot .0101=1.111$. We obtain

$$
         \log(f/h)\le\log(H(s)/h)
           \ll L_k(\log s)/K
           =O(\lambda^{.911}\log\lambda)=o(\lambda).
$$

But at the rescaling limit the positive increments alone give at least $.1C_8\lambda\log\lambda$, exceeding the cumulative losses by more than $\lambda$. Thus we cannot reach that limit. These estimates apply to the earliest proposed failure, since the length bound includes both provisional limits. It follows that the prescribed number of batches can be finished, contradicting the lower bound on $N$. $\blacksquare$
