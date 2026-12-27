---
namespace: 34_diameter/2_forward
imports:
  - 1_passage.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../26_ranks/1_actions.md
  - ../26_ranks/4_history.md
  - ../26_ranks/6_charge.md
  - ../26_ranks/7_trials.md
  - ../27_compression/2_radius.md
  - ../33_tests/1_growth.md
  - ../33_tests/4_moments.md
---

# Length and volume throughout the iteration

The number of reductions is fixed once $t$ is fixed. We bound the number of charged restrictions by the rank calculation. In contrast, every enlargement used to seek a flat interval is paid for from the same increase in log volume as the tests before a trial.

---

<a id="34_diameter/2_forward::def::procedure"></a>`def::procedure` << [34_diameter/1_passage::def::level](1_passage.md#34_diameter/1_passage::def::level), [33_tests/1_growth::def::choices](../33_tests/1_growth.md#33_tests/1_growth::def::choices), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [27_compression/2_radius::def::flat](../27_compression/2_radius.md#27_compression/2_radius::def::flat), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial)

**Definition (Procedure and accumulated increase).**
Start with the parent $(P,S)$ and the natural module with weight one. It is a current action by [trials](../33_tests/4_moments.md#33_tests/4_moments::cor::trials) and [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size), with one selected factor, inner labels and $f=h$. Take the first input of [entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry). Starting at $j=0$, run levels until reaching $J_*$. Throughout, keep a nonnegative number $G$ initially zero.

1. **Before a step.** At the current action form the test of the level. Use [choices](../33_tests/1_growth.md#33_tests/1_growth::def::choices) with $C_R$ fixed as in [trials](../33_tests/4_moments.md#33_tests/4_moments::cor::trials). If one of the first family of inequalities fails at $i'$, replace $Y$ by $Y^{U^{i'}}$ and add $i'\log 2$ to $G$. If the second inequality is tested and fails, one may instead replace $Y$ by $Y^{P_s^{C_R}}$ and add $u$ to $G$. After any such change recompute the tests with the new letters. When they all hold take a step by [trials](../33_tests/4_moments.md#33_tests/4_moments::cor::trials). After a charge continue at this level with the new action.

2. **After reduction.** Keep $(H,Z)$ fixed. Starting from $s_0$ of [flat](../27_compression/2_radius.md#27_compression/2_radius::def::flat), take $s_i=s_0 u_*^i$ and $b_i=\log|\Sigma^{s_i}|$. On finding $b_{i+1}>2b_i$ add $\log 2$ to $G$ and continue the search. At the first $b_{i+1}\le2b_i$ use [change](1_passage.md#34_diameter/1_passage::lem::change) with $s=s_i$. This gives the next input and we increase $j$ by one. No test from part 1 is made during this search.

At any instant use $f_{\rm cur}$ for the current log size of labels, using $b_i$ while searching in part 2. Count length by the product of all successive bounds on generator lengths in preceding letters. During a search count $s_i$ from $Z$ and allow another factor $u_*$ for the next test or for the change.

---

<a id="34_diameter/2_forward::lem::lengths"></a>`lem::lengths` << [def::procedure](#34_diameter/2_forward::def::procedure), [26_ranks/4_history::def::history](../26_ranks/4_history.md#26_ranks/4_history::def::history), [26_ranks/6_charge::def::test](../26_ranks/6_charge.md#26_ranks/6_charge::def::test), [33_tests/1_growth::def::choices](../33_tests/1_growth.md#33_tests/1_growth::def::choices), [25_comparison/2_windows::def::small](../25_comparison/2_windows.md#25_comparison/2_windows::def::small)

**Lemma (The cost up to a first crossing).**
For every valid initial segment ending before $G$ reaches $K^{\delta+4t}$ the following estimates hold, also allowing the next operation including any one enlargement that crosses this threshold.

$$
  \begin{gathered}
       \text{product of the generator length bounds}=X^{o(1)},\\
       \log f_{\rm cur}\ge k+G-o(L_-).
  \end{gathered}
$$

The product counts actual changes of generators, with at most one additional factor for the current test. A test that leaves the letters unchanged incurs no cumulative cost. Local models used to establish a step also leave the letters unchanged.

**Proof.**

1. **Restrictions and log sizes.** The history at every level has the form in [history](../26_ranks/4_history.md#26_ranks/4_history::def::history) by [reduce](../26_ranks/7_trials.md#26_ranks/7_trials::lem::reduce). Its charges all satisfy $\ell_i(x_i)>\sigma\rho$, so by [sum](../26_ranks/6_charge.md#26_ranks/6_charge::prop::sum) there are $O(w/\sigma)$ of them per level, including every unfinished one. There is at most one further step and one change at a flat interval per level. By [step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step) and [change](1_passage.md#34_diameter/1_passage::lem::change) each decreases the log of the current log size by at most $20\log K$. Thus the total possible loss is

   $$
          O_t((1+K^{\delta+.4t})\log K)=o(L_-).
   $$

   Every recorded increase in $G$ is a lower bound for an actual increase of $\log f_{\rm cur}$. Entering a search costs nothing since $b_0\ge f_H$. The change at the end of the search uses the last $b_i$ as its starting value, so these gains persist. This proves the second bound.

2. **The powers $U,u_*$.** Ignoring the second growth test for now, each step uses at most $U$. The first growth test and failed search intervals use a total of $O(K^{\delta+4t})$ factors $U$ or $u_*$ since each such factor adds $\log 2$ to $G$. This includes a possible last enlargement because $i'\le I_+$. Each search also uses $s_0$ once and at most one extra factor $u_*$. Since $J_*$ is fixed and $\log s_0=O_t(K_b)=o(K)$, these contributions together have total log length

   $$
          O_t\big(K_b+K^{\delta+4t+.5+450t}\big)
                 =O_t(K_b+K^{1-46t})=o(K).
   $$

3. **The second growth test.** Its parameters are fixed throughout the iteration by the starting $k$. When used, each failure costs $C_R\log P_s$ and gains at least $u$ in the log of the log size. Including one last attempt, the total log length for this test is at most

   $$
          C_R\log P_s\left(1+\frac{K^{\delta+4t}}{u}\right).
   $$

   In the middle range this is $O_t(K^{\eta_m}+K^{1-21t})$ by $\eta_m+\delta+4t-\beta_m=1-21t$. In the reduced part of the large range it is $O_t(K^{\eta+2t}+K^{1-96t})$, with $\eta+2t<1-248t$. Both are $o(K)$, and there is no such cost elsewhere. $\blacksquare$

---

<a id="34_diameter/2_forward::prop::forward"></a>`prop::forward` << [def::procedure](#34_diameter/2_forward::def::procedure), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [27_compression/2_radius::def::flat](../27_compression/2_radius.md#27_compression/2_radius::def::flat)

**Proposition (Completion of all levels).**
The procedure reaches an input at $J_*$. Its actions and all the intervening changes satisfy the stated length and volume hypotheses, with product of successive length bounds $X^{o(1)}$. In particular all current actions and all groups at reductions have log size of labels at least $h e^{-L_-}$ and generators of parent length at most $X^{F-4}$.

**Proof.**
Consider any prefix up to a possible first crossing in [lengths](#34_diameter/2_forward::lem::lengths). At the start of each test the rank bound is inherited by restriction as in [entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry). The current flags give the required trial by [invariant](../26_ranks/6_charge.md#26_ranks/6_charge::lem::invariant) and [trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial). Changing the letters alone keeps all group actions and the rank bound, and the slow coordinates are determined anew. In the small range inner labels persist by [step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step) and [change](1_passage.md#34_diameter/1_passage::lem::change).

More explicitly, the bounds for a completed prefix in [lengths](#34_diameter/2_forward::lem::lengths) imply $f_{\rm cur}\ge he^{-L_-}>0$ and parent lengths at most $X^{F-4}$ before any new trial. If the tests hold, [trials](../33_tests/4_moments.md#33_tests/4_moments::cor::trials) gives the step and [reduce](../26_ranks/7_trials.md#26_ranks/7_trials::lem::reduce) permits the charge or the reduction. The same prefix bounds after that step give the length and size conditions on $(H,Z)$ in [change](1_passage.md#34_diameter/1_passage::lem::change). The prospective length bound for the next interval gives $u_*s_i=X^{o(1)}$ before one attempts the change. Thus a successful interval always permits that lemma. This verifies the hypotheses by induction up to and including any first crossing.

All the labels counted by $f_{\rm cur}$ come from parent words of length at most $X^F$. Hence [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) gives

$$
    k+G-o(L_-)\le\log f_{\rm cur}
          \le\log H(X^F)\le k+FL .
$$

Since $FL+o(L_-)=o(K^{\delta+4t})$, a first crossing is impossible. Every enlargement in part 1 and every failed interval in part 2 of [procedure](#34_diameter/2_forward::def::procedure) increases $G$ by at least $\log 2$. There are finitely many charges by [sum](../26_ranks/6_charge.md#26_ranks/6_charge::prop::sum). Consequently each level ends with a reduction and a successful change after a finite number of operations. This proves the proposition. $\blacksquare$
