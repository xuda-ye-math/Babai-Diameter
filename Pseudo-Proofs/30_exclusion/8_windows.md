---
namespace: 30_exclusion/8_windows
imports:
  - 1_data.md
  - 7_induction.md
---

# Two volume windows for soluble subsets

We use the local environment<sup>[environment](1_data.md#30_exclusion/1_data::as::environment)</sup> with $P$ chosen below. Let $X\to\infty$ through integers, $K=\log X$, $0<t\le10^{-6}$ fixed and $\delta=.5-500t$. Write $\log^+ z=\max(0,\log z)$ for $z>0$ and $h(Y)=\log|Y|$ for a nonempty finite set.

---

<a id="30_exclusion/8_windows::cor::weak_exclusion"></a>`cor::weak_exclusion` << [30_exclusion/1_data::as::environment](1_data.md#30_exclusion/1_data::as::environment)

**Corollary (Soluble subsets with an ambient order bound).**
Use the environment at $P=X$ and assume $\log|T|\le X$. Let $b_0>0$ satisfy

$$
        \log b_0\ge (1-o(1))K^{.5+100t},\qquad
        \log^+(d/b_0)\le K^{\delta+2.1t}+O(1).
$$

Choose either of the pairs

$$
       (u,v)=(\delta+44t,\delta+51t)
             \quad\text{or}\quad
       (u,v)=(.5+294t,.5+301t).
$$

Suppose $h(C_{\lfloor\exp(K^v)\rfloor})\le 3b_0$. Then for all sufficiently large $X$, every nonempty set $Y\subseteq C_{\lfloor\exp(K^u)\rfloor}$ generating a soluble subgroup satisfies

$$
                          h(Y)< b_0/K^{3t}.
$$

**Proof.**
Otherwise pass to a sequence of violations with a fixed exponent pair. Take

$$
   k=K,\quad A=\delta,\quad f=b_0,\quad
   W=K^{\delta+3.5t},\quad J=2K^{3t},
   \qquad Y_{\rm in}=\{1\}\cup Y\cup Y^{-1}.
$$

For both choices $u\ge A+44t$ and $v\ge\max(A+51t,u+2t)$. Also $\log f\gg K^{A+80t}$ and $\log K+\log(2+d/f)=o(W)$, while $JW=2K^{A+6.5t}\le K^{A+7t}$. The symmetrized set generates the same soluble group and has log size at least $f/J$. Hence [window](1_data.md#30_exclusion/1_data::as::window) holds, contradicting [exclusion](7_induction.md#30_exclusion/7_induction::thm::exclusion). $\blacksquare$

---

<a id="30_exclusion/8_windows::cor::middle_exclusion"></a>`cor::middle_exclusion` << [30_exclusion/1_data::as::environment](1_data.md#30_exclusion/1_data::as::environment)

**Corollary (Soluble subsets on a smaller model scale).**
Put

$$
 \begin{gathered}
       \eta_m=.75+410t,\qquad \beta_m=.25-65t,\qquad
       P_m=\lceil\exp(K^{\eta_m})\rceil,\qquad k_m=\log P_m,\\
       \delta_0=(\beta_m+t)/\eta_m,\qquad A_0=2\delta_0 .
 \end{gathered}
$$

Use the environment at $P=P_m$. Let $f>0$ satisfy

$$
       \log f\ge(1-o(1))K^{.5+100t},\qquad
       \log^+(d/f)\le K^{\beta_m}+O(1),\qquad
       h(C_{\lfloor\exp(k_m^{A_0+51t})\rfloor})\le 3f .
$$

For every sequence of nonempty sets $Y\subseteq C_{\lfloor\exp(k_m^{A_0+44t})\rfloor}$ satisfying $\operatorname{dl}\langle Y\rangle=o(k_m)$, we have for all sufficiently large $X$

$$
                             h(Y)<f/k_m^{\delta_0+3t}.
$$

**Proof.**
If the inequality fails along a subsequence, take $Y_{\rm in}=\{1\}\cup Y\cup Y^{-1}$ there and use

$$
    k=k_m,\quad A=A_0,\quad u=A_0+44t,\quad v=A_0+51t,\qquad
    W=k_m^{\delta_0+3.5t},\quad J=2k_m^{\delta_0+3t}.
$$

Here $0<A_0\le2/3$ and $k_m\sim K^{\eta_m}$. We have

$$
      \eta_m(A_0+80t)=.5-128t+80\eta_m t<.5+100t,\qquad
      \eta_m(\delta_0+3.5t)=\beta_m+(1+3.5\eta_m)t>\beta_m.
$$

Consequently $\log f\gg k_m^{A_0+80t}$ and $\log k_m+\log(2+d/f)=o(W)$. Also $JW=2k_m^{A_0+6.5t}\le k_m^{A_0+7t}$. The symmetrized set has log size at least $f/J$ and its generated group retains the derived length bound. These are the hypotheses of [window](1_data.md#30_exclusion/1_data::as::window) using its derived length alternative. This contradicts [exclusion](7_induction.md#30_exclusion/7_induction::thm::exclusion). $\blacksquare$
