---
namespace: 22_diameter/3_prefix
imports:
  - ../10_scales/1_parameters.md
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - 1_steps.md
  - 2_totals.md
---

# Radius and center along a prefix

The bound on total loss controls the radius. At a contraction the radius decreases fast enough to pay for the movement of the center, even when the number of contractions is very large.

---

<a id="22_diameter/3_prefix::def::potential"></a>`def::potential` << [22_diameter/2_totals::def::prefix](2_totals.md#22_diameter/2_totals::def::prefix), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Definition (Radius relative to log size).**
Let $s_i$ be the number of contractions before state $i$, and put

$$
   C_0=10^8,\qquad
   \Psi_i=\log r_i-C_0 j\ell\log b_i,\qquad
   \Lambda=\tfrac12 m\log R .
$$

The logarithm of $b_i$ is defined since $b_i\ge\log 2$.

---

<a id="22_diameter/3_prefix::lem::balance"></a>`lem::balance` << [def::potential](#22_diameter/3_prefix::def::potential), [22_diameter/1_steps::def::steps](1_steps.md#22_diameter/1_steps::def::steps)

**Lemma (Changes of the potential).**
For some $C_1$ uniform over all prefixes and all sufficiently large indices of the chosen sequence, every prefix of length $n$ satisfies

$$
                \log r_n+s_n\Lambda\le C_1 jW\ell .
$$

**Proof.**
Write $t=r_{i+1}/r_i$ for a single step. By [potential](#22_diameter/3_prefix::def::potential),

$$
         \Psi_{i+1}-\Psi_i=\log t-C_0j\ell\log(b_{i+1}/b_i).
$$

We use the bounds of [steps](1_steps.md#22_diameter/1_steps::def::steps) in turn.

1. **Enlargements.** Each increases the potential by at most $\log R$. There are $O(W)$ in all by [counts](2_totals.md#22_diameter/2_totals::lem::counts), contributing $O(jW\ell)$.
2. **Growth.** In the first case the change is at most $1201\log R-C_0 j\ell\log(1.001)<0$, since $\log R\sim j\ell$. In the second case the change is at most $(1-C_0 j)\log t<0$.
3. **Width reductions.** These occur only with $b_i<b_*$ and have $b_{i+1}\ge\log 2$. Thus $\log(b_i/b_{i+1})\le\sqrt j\,\ell$. By [counts](2_totals.md#22_diameter/2_totals::lem::counts) they occur at most $O(\ell)$ times. Their total contribution is at most


   $$
           O\big(\ell(W^{.95}+C_0j\ell\sqrt j\,\ell)\big)=o(W\ell)
   $$

   since $j\le\sqrt{\log\ell}$.
4. **Strict steps of both kinds.** Their number is $O(W)$ by [counts](2_totals.md#22_diameter/2_totals::lem::counts). Each incurs $\log t\le1201\log R$. By [totals](2_totals.md#22_diameter/2_totals::prop::totals) their total contribution is at most $O(W\log R+C_0j\ell W)=O(jW\ell)$.
5. **Contractions.** Each gives

   $$
       \Psi_{i+1}-\Psi_i
       \le -(m-1/3)\log R+C_0j\ell\log(2M)\le-\Lambda .
   $$

   Indeed $\log(2M)=O(\ell)$ by [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit), whereas $m/\ell\sim\sqrt j\to\infty$.

At the initial state of [first](1_steps.md#22_diameter/1_steps::lem::first), $r_0=1$ and $h(S)\ge\log 2$, so $\Psi_0\le C_0 j\ell|\log(\log 2)|$. The final state satisfies $b_n\le h(Q_n)\le h(G)<Y$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), with $Q_n$ its quotient. Consequently

$$
   \log r_n+s_n\Lambda
        \le \Psi_0+O(jW\ell)+C_0 j\ell\log Y\ll jW\ell .
$$

This argument never uses the query bound at the final state. $\blacksquare$

---

<a id="22_diameter/3_prefix::prop::legal"></a>`prop::legal` << [def::potential](#22_diameter/3_prefix::def::potential), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [22_diameter/1_steps::def::steps](1_steps.md#22_diameter/1_steps::def::steps)

**Proposition (Control including the last state).**
Every prefix of length $n$ satisfies, uniformly,

$$
 \delta_n\le 2R^{1155}\exp(C_1 jW\ell),\qquad
              \max(r_n U_*,1)+2\delta_n\le P^{o(1)}<P^2 ,
$$

with $C_1$ as in [balance](#22_diameter/3_prefix::lem::balance). Thus every final state satisfies the query bound.

**Proof.**
We have $\delta_0=0$ by [first](1_steps.md#22_diameter/1_steps::lem::first). Only contractions can increase $\delta_i$, each by at most $r_i R^{1155}$. Immediately before the contraction numbered $a+1$, the initial part ending at that input is itself a prefix with $a$ contractions. By [balance](#22_diameter/3_prefix::lem::balance) at that point, $r_i\le\exp(C_1 jW\ell-a\Lambda)$. Hence

$$
    \delta_n\le
         R^{1155}\exp(C_1 jW\ell)\sum_{a=0}^{s_n-1} e^{-a\Lambda}
         \le 2R^{1155}\exp(C_1 jW\ell).
$$

Apply [balance](#22_diameter/3_prefix::lem::balance) also to $r_n$. Now $\log U_*\sim W\ell$, $\log R\sim j\ell$ and $jW\ell=o(\log P)$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). The combined estimate follows. $\blacksquare$
