---
namespace: 15_descent/7_powers
imports:
  - ../12_coordinates/3_adjoint.md
  - ../14_extremum/2_budget.md
  - ../14_extremum/3_models.md
  - ../14_extremum/4_records.md
  - 1_data.md
  - 5_step.md
---

# Keeping a power of the original length

For $k>\lambda^{110}$ the loss allowed in the log of the volume is large enough to complete the rank reductions without resetting the radii. We retain a bound for all relatively short products in the resulting pair.

---

<a id="15_descent/7_powers::def::terminal"></a>`def::terminal` << [14_extremum/2_budget::as::counterexample](../14_extremum/2_budget.md#14_extremum/2_budget::as::counterexample), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action), [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range), [12_coordinates/3_adjoint::def::cost](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::def::cost)

**Definition (Terminal pair).**
In the range $k>\lambda^{110}$ call a stable pair $(\Gamma,Y)$ terminal if

$$
 \begin{gathered}
   Y\subseteq V_{\exp(K^{.5})},\qquad
   f\ge h\exp(-k^{.0095}),\qquad
   \log|\Sigma^{\lfloor\exp(k^{.36})\rfloor}|\le 2f,\\
   \ell(x)\le n^3 e^{-12w}
          \quad\text{for all }x\in C_{\lceil K^{100}\rceil}.
 \end{gathered}
$$

The rank bound is for the full inner action, including coordinates outside the slow projection.

---

<a id="15_descent/7_powers::prop::entry"></a>`prop::entry` << [def::terminal](#15_descent/7_powers::def::terminal), [15_descent/5_step::def::stage](5_step.md#15_descent/5_step::def::stage), [14_extremum/3_models::def::scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales)

**Proposition (Entry into the terminal range).**
If $k>\lambda^{110}$ along the sequence of violations, a terminal pair exists for all sufficiently large $X$ on this subsequence.

**Proof.**
Put $\kappa=k^{-.0001}$ and $\sigma=k^{-.0002}$. Use the levels

$$
      J=\left\lceil\frac{12w}{.0001\log k}\right\rceil,\qquad
      R_j=n^3\kappa^{J-j},\qquad
      M_j=\left\lceil\exp(K^{.45}k^{.02j})\right\rceil
                  \quad(0\le j\le J).
$$

Since $k\le K$ and $c<10^{-6}$,

$$
      \log M_J\le 2K^{.47+2400c}<K^{.48},\qquad
      R_j\ge n^3 k^{-.0001}e^{-12w}>n^3/K .
$$

By [compare](../14_extremum/2_budget.md#14_extremum/2_budget::lem::compare), $H(M_J)\le 2h$ since $L_k=O(K^{.0101})$ here. Start with $(P,S)$ at level $J$ with $f=h$ and $N=n^3$. At level $j>0$ we have $\ell\le R_j$ on $C_{M_j}$. Use a stage with $\rho=R_j$, $r=R_{j-1}$ and $M=M_{j-1}$. As $N$ is nonincreasing, $\sigma\rho\ge NK^{-12}$.

The loss in $\log f$ in any prefix, including any unfinished transition, is at most

$$
   O(J k^{.0002}\log k)=O(k^{.0002}(\lambda+\log k))=o(k^{.0095})
$$

by [cost](5_step.md#15_descent/5_step::cor::cost), since $\lambda\le k^{1/110}$ and $.0002+1/110<.0095$. This verifies the lower volume condition through a prospective first failure, as the size estimates for the next pair use the preceding data. As long as the length of each letter in $S$ stays at most $M_J$, we have $f\le H(M_J)\le2h$. Hence at most $O(k^{.0095})$ growth steps occur in the entire prefix. There are $O(k^{.0002})$ other operations per stage.

Now include one further operation in the count for the current stage. With $U=M_{j-1}^{C_U}$,

$$
       M_{j-1}(2U)^{O(k^{.0095})}<M_j
$$

because the ratio of successive logarithms is asymptotic to $k^{.02}$. This verifies the radius inequality in [cost](5_step.md#15_descent/5_step::cor::cost) and bounds the total multiplier of letter lengths in this stage by $M_j/M_{j-1}$. Over all stages the bound telescopes to $M_J/M_0$, also for intermediate alphabets. Thus neither the available radius nor the length limit can fail first. The bounds on the numbers of operations imply completion of all stages.

At level zero, $\ell\le R_0\le n^3 e^{-12w}$ on $C_{M_0}$ and $\log|\Sigma^{M_0}|\le H(M_J)\le2h$. We also have $f\ge h\exp(-o(k^{.0095}))$. Take consecutive powers of $u=\lceil\exp(k^{.36})\rceil$ up to $\exp(k^{.39})$. There are $\gg k^{.03}$ intervals. The total increase in the log of the log size over these intervals is $o(k^{.0095})+O(1)$. For some left endpoint $t$,

$$
                     \log|\Sigma^{tu}|\le2\log|\Sigma^t|.
$$

Replace $Y$ by $Y^t$ and choose the slow coordinates again. The full action is unchanged, $t\lceil K^{100}\rceil\le M_0$, and the new letters have length at most $M_J$ in $S$. This gives all four terminal conditions. $\blacksquare$
