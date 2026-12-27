---
namespace: 32_coordinate/4_restart
imports:
  - 1_windows.md
  - 2_cosets.md
  - ../25_comparison/1_weight.md
  - ../26_ranks/7_trials.md
---

# Obtaining a group from low differences

A relatively small set of differences may be lost in the error of a soluble coset estimate at the original scale. We add a short list of auxiliary generators temporarily, and then remove the auxiliary factor before passing to a subgroup.

---

<a id="32_coordinate/4_restart::lem::restart"></a>`lem::restart` << [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [32_coordinate/1_windows::def::ranges](1_windows.md#32_coordinate/1_windows::def::ranges), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Lemma (Changing the generating set before restriction).**
In the action case take a trial with $\log|\Sigma^U|\le2f$. Suppose $1\in B=B^{-1}\subseteq C_{2L'}$ and

$$
          \log|B|\ge f/(2k^5),\qquad
          \ell(y)\le\kappa\rho/8\quad
             \left(y\in(B^{\Sigma^{\mathcal M}})^{\mathcal M}\right).
$$

Then there is a low step.

**Proof.**

1. **Adding generators.** Choose $Y_0\subseteq Y$ symmetric containing $1$, generating $\Gamma$, of size at most $4X+1$ by successive doublings. To it adjoin lifts in $Y^{2L'}$ of $B$ and their inverses, giving $Y_+$ with label set $\Sigma_+$. For $1\le i\le T_0$,

   $$
           f/(2k^5)\le\log|\Sigma_+^i|\le2f
   $$

   by [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes). Among successive powers of $E$ up to $T_0$ there are $\gg K^{4t}$ intervals. The total increase of the log of the displayed quantity is $O(\log k)$. Hence some left endpoint $a'$ gives

   $$
          \log|\Sigma_+^{a'E}|\le2\widetilde f,\qquad
                      \widetilde f=\log|\Sigma_+^{a'}|.
   $$

   Use the same group with letters $\widetilde Y=Y_+^{a'}$. The parent length of $\widetilde Y^{2r}$ is at most $X^F$, since $4rL'T_0=X^{o(1)}$. We have $\widetilde f\ge he^{-4L_-}$ since $f\ge he^{-L_-}$. Thus [ranges](1_windows.md#32_coordinate/1_windows::def::ranges) applies, with slow coordinates determined from these letters.

2. **Removing auxiliary factors.** For each label of $\widetilde Y$ choose a word of length at most $a'$ in $Y_+$. Move letters of $Y_0$ to the right. Fix the most frequent right factor and remove it. At log cost at most $a'\log(4X+1)=o(\widetilde f)$ by [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes), we get distinct labels of words in $\widetilde Y^2$. Each label is a product of at most $a'$ conjugates of elements of $B$ by elements of $\Sigma^{a'}$. All are inner because $A_0$ is normal.

   Use [restrict](2_cosets.md#32_coordinate/2_cosets::cor::restrict) on these labels with the indicated lifts and $b=2$. The resulting letters $Z\subseteq\widetilde Y^4\subseteq Y^{8L'T_0}$ give $f'\ge(1-o(1))\widetilde f\ge f K^{-20}$. Every element of $Z^M$ has original label a product of at most $2a'M\le\mathcal M$ conjugates of the permitted kind. The original length is at most $8L'T_0M<U$ by the exponents in [scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales) and [ranges](1_windows.md#32_coordinate/1_windows::def::ranges). Each product in the hypothesis has a lift of length $\le\mathcal M(2L'+2\mathcal M)<U$. The rank test agrees on both short lifts of the same label by [trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial). This proves the low step. $\blacksquare$
