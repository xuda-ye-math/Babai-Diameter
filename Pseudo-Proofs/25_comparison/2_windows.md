---
namespace: 25_comparison/2_windows
imports:
  - 1_weight.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../6_diameter/2_socle.md
  - ../7_local/2_trace.md
  - ../7_local/4_balls.md
  - ../11_support/2_minimum.md
---

# Actions and models on the parent group

---

<a id="25_comparison/2_windows::def::action"></a>`def::action` << [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::selected](1_weight.md#25_comparison/1_weight::def::selected), [6_diameter/2_socle::def::socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Definition (Current action).**
Suppose $\log n>20a$. For $\Gamma\le P$ let $A_0(\Gamma)$ be the product of the selected factors of the socle of $q_\Gamma\Gamma$, regarded as a subgroup by putting all other coordinates equal to one. Use the full conjugation action

$$
  \alpha_\Gamma:\Gamma\longrightarrow\operatorname{Aut}(A_0(\Gamma)).
$$

It contains the inner group and may permute isomorphic factors. We abbreviate $\alpha_\Gamma$ to $\alpha$ and $A_0(\Gamma)$ to $A_0$. For a symmetric generating set $Y\subseteq V_{X^{F+20}}$ of $\Gamma$ containing $1$ put

$$
   A=\alpha\Gamma,\qquad \Sigma=\alpha Y,\qquad f=h(\Sigma).
$$

For the parent group alone we always allow $\Gamma=P$, $\alpha_P$ the identity after identifying $P$ with its inner group, also when $\log n\le20a$.

---

<a id="25_comparison/2_windows::def::separated"></a>`def::separated` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [25_comparison/1_weight::def::scales](1_weight.md#25_comparison/1_weight::def::scales)

**Definition (Separation).**
A separated model at $X$ has dimension $d\le X^3$, error at most $X^{-1000}$, operator distance at least $10^{-5}$ from the identity and absolute trace gap $\gamma=10^{-36}/4$ at every nonidentity element.

---

<a id="25_comparison/2_windows::lem::windows"></a>`lem::windows` << [def::separated](#25_comparison/2_windows::def::separated), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](1_weight.md#25_comparison/1_weight::def::weight), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Lemma (Parent model and minimum support).**
There is a separated model on $V_{DX^{-C_L}}$. For any fixed $b>0$ and any fixed accuracy exponent $c\ge1000$, a separated model on $V_{X^b}$ can be taken of error at most $X^{-c}$ with $\log(2d)\le k+O_{b,c}(L)$. Moreover,

$$
                   p(x)\ge nK^{-1.01}\qquad
                     (1\ne x\in V_{DX^{-7\mathscr R}}).
$$

**Proof.**
Apply [large_window](../7_local/4_balls.md#7_local/4_balls::lem::large_window) to $A_s=V_s$ and $J=S$. The first radius is the endpoint in that lemma. At any fixed power the radius condition follows from [size](1_weight.md#25_comparison/1_weight::lem::size). The dimension bound there uses $H(X^{b+c'})$ for some fixed $c'$ depending only on $c$. By [comparison](1_weight.md#25_comparison/1_weight::lem::comparison) this is at most $h\exp((b+c')L)$.

For the last assertion use the temporary symmetric generating set $V_{DX^{-7\mathscr R}}$, which contains $S$. Its $X^{4000}$-th power is contained in $V_{DX^{-C_L}}$ by [weight](1_weight.md#25_comparison/1_weight::def::weight). The restricted model therefore satisfies [window](../11_support/2_minimum.md#11_support/2_minimum::as::window) in the word metric of this generating set. Apply [long_support](../11_support/2_minimum.md#11_support/2_minimum::cor::long_support) with radius parameter one. $\blacksquare$
