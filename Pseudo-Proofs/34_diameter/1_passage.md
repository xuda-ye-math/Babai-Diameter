---
namespace: 34_diameter/1_passage
imports:
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../26_ranks/1_actions.md
  - ../26_ranks/4_history.md
  - ../26_ranks/6_charge.md
  - ../26_ranks/7_trials.md
  - ../27_compression/2_radius.md
  - ../27_compression/3_probes.md
  - ../27_compression/5_transfer.md
  - ../28_small/1_window.md
  - ../28_small/2_prefix.md
  - ../28_small/4_transition.md
  - ../32_coordinate/1_windows.md
  - ../32_coordinate/2_cosets.md
---

# Changing the current group at a flat interval

From now on assume the extremal sequence. The group at the end of a level carries generators for which ranks on a long ball are controlled. We keep these generators for choosing the probes. A larger ball will be used as the generating set only for obtaining enough new labels.

---

<a id="34_diameter/1_passage::def::level"></a>`def::level` << [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [26_ranks/4_history::def::history](../26_ranks/4_history.md#26_ranks/4_history::def::history), [26_ranks/6_charge::def::test](../26_ranks/6_charge.md#26_ranks/6_charge::def::test), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [26_ranks/7_trials::def::reduced](../26_ranks/7_trials.md#26_ranks/7_trials::def::reduced)

**Definition (A rank level).**
A level starts with an input at $j<J_*$. The input spaces and their weights remain fixed during the level. At each trial use $\ell_i$ of [test](../26_ranks/6_charge.md#26_ranks/6_charge::def::test) for the current group, where $i$ is one plus the number of charges so far at this level.

A change of letters alone leaves the current group unchanged. For a step use [reduce](../26_ranks/7_trials.md#26_ranks/7_trials::lem::reduce). If there is a charge, restrict to the resulting group with the new letters and keep the charge in the history. Otherwise we have a reduction of a low step. We denote the resulting action by $(H,Z)$, with label set $\Sigma=\alpha_H Z$. This is the last step of the level. A subsequent passage to a new input at $j+1$ will complete the level.

---

<a id="34_diameter/1_passage::lem::change"></a>`lem::change` << [def::level](#34_diameter/1_passage::def::level), [27_compression/2_radius::def::flat](../27_compression/2_radius.md#27_compression/2_radius::def::flat), [27_compression/3_probes::def::probes](../27_compression/3_probes.md#27_compression/3_probes::def::probes), [25_comparison/2_windows::def::small](../25_comparison/2_windows.md#25_comparison/2_windows::def::small), [28_small/1_window::def::parameters](../28_small/1_window.md#28_small/1_window::def::parameters), [32_coordinate/1_windows::def::ranges](../32_coordinate/1_windows.md#32_coordinate/1_windows::def::ranges)

**Lemma (A new input and its return estimate).**
After a reduction suppose $Z\subseteq B_{X^{F-3}}$, $f_H=\log|\Sigma|>0$, $f_H\ge he^{-4L_-}$, with inner labels in the small range. Suppose an integer $s\ge s_0$ satisfies $u_*s=X^{o(1)}$ and

$$
              b=\log|\Sigma^s|,\qquad \log|\Sigma^{u_*s}|\le2b .
$$

Then $b\ge K^{1/2}$ and we obtain a new input $(J,Y',\mathscr E')$ at $j+1$ satisfying

$$
       J\le H,\qquad Y'\subseteq Z^{u_*s},\qquad
             f'=\log|\alpha_J Y'|\ge b K^{-20}.
$$

In the small range its labels are inner. The new input and the starting family $\mathscr E$ have the reverse estimate of [passage](../27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) with lengths measured in $Z$.

**Proof.**
On $H$ consider the temporary letters $Z^{3s}$ with log size of labels $b'\in[b,2b]$. Their parent lengths are at most $X^{F-2}$.

1. **Small range.** We have $3Q_0\le u_*$ by [parameters](../28_small/1_window.md#28_small/1_window::def::parameters). Hence the temporary action satisfies [bounded](../28_small/2_prefix.md#28_small/2_prefix::def::bounded), giving $b'\gg K^{2\mu}$ by [prefix](../28_small/2_prefix.md#28_small/2_prefix::lem::prefix). Thus $b\ge K^{1/2}$ and the interval is flat. Apply [passage](../27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) with the original letters $Z$. The resulting sample $\mathcal A$ lies in $Z^{6s}$, with distinct labels of log size at least $b/(2\lambda^2)\ge b'K^{-\theta}$.

   Apply [ordinary](../28_small/4_transition.md#28_small/4_transition::thm::ordinary) using the temporary letters and the sample itself as lifts, of length at most two in these letters. The resulting inner action on $J\le\langle\mathcal A\rangle$ has log size $f'\ge b'K^{-\nu}$. Its generators lie in $Z^{6sL_0^6}\subseteq Z^{u_*s}$ by [small](../25_comparison/2_windows.md#25_comparison/2_windows::def::small).

2. **Other ranges.** Here $b\ge f_H\ge h e^{-4L_-}$ implies $b\ge K^{1/2}$ and $K e^w=o(b/\lambda^2)$. Take the sample from [passage](../27_compression/5_transfer.md#27_compression/5_transfer::thm::passage). For the temporary action, $3E\le u_*$ by [sizes](../32_coordinate/1_windows.md#32_coordinate/1_windows::lem::sizes). The sample has inner labels of length at most two in these letters, of log size at least $b/(2\lambda^2)\ge b'K^{-2t}/2$. By [restrict](../32_coordinate/2_cosets.md#32_coordinate/2_cosets::cor::restrict) the differences of a subset of the sample generate a stable $J\le\langle\mathcal A\rangle$ with $f'\ge b/(4\lambda^2)$. These generators lie in $Z^{12s}\subseteq Z^{u_*s}$.

In both cases apply the conclusion of [passage](../27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) to this $J$ with its new generators. This gives the family with all the required forward and reverse properties. $\blacksquare$
