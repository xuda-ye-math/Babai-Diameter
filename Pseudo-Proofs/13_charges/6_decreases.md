---
namespace: 13_charges/6_decreases
imports:
  - ../1_foundations/1_notation.md
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
  - 3_powers.md
---

# A common transition using a centralizer

A table centralized by one nonidentity element gives a strict decrease. When the decrease loses a large fraction of the logarithmic table size we will also use a family of powers. The powers can be chosen after the transition itself has been fixed.

---

<a id="13_charges/6_decreases::def::cost"></a>`def::cost` << [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [13_charges/3_powers::def::family](3_powers.md#13_charges/3_powers::def::family)

**Definition (A loss parameter for transitions).**
For a collection of transitions on the sequence, a loss parameter $\beta\ge0$ will have the following meaning. Every transition in the collection carries a strict witness, and its input and output logarithmic table sizes satisfy

$$
                      \log^+(b/b')=O(1+\beta),
           \qquad \log^+u=\max(0,\log u).
$$

Along every subsequence of indices with one of these transitions chosen at each index and $\beta\to\infty$, there are eventually families as in [family](3_powers.md#13_charges/3_powers::def::family) for the actual table $T$ used to form $H'=q^{-1}(\langle T\rangle)$, with

$$
 \begin{gathered}
          \log k\gg\beta,\qquad k=P^{o(1)},\qquad w=10\log k,\\
          w^2+w\Gamma=o(F),\qquad h(V_{w^6})=F+o(F).
 \end{gathered}
$$

All constants in the bounds with $O$ and $\gg$ are uniform in the collection. The conditions on a subsequence concern the same transitions and the same tables throughout. A bounded loss parameter needs no family.

---

<a id="13_charges/6_decreases::lem::centralizer"></a>`lem::centralizer` << [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate)

**Lemma (A transition from one table).**
Assume the current state satisfies [ready](../12_states/1_state.md#12_states/1_state::as::ready). Suppose $0<t\le U_*$ and $T=T^{-1}\ni1$ satisfies

$$
 T\subseteq D_t\cap C_Q(x),\qquad 1\ne x\in Q,\qquad |x|\le P^9 .
$$

Let $L=\langle T\rangle$. If $h(\rho_L(T))>0$, one can take the state on $H'=H_L$ with $A'=\rho_L(T)$, $r'=rt$ and $\delta'\le\delta$. It has a strict witness at $H$, namely $x$.

**Proof.**
All elements of $T$ have representatives of length at most $2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). By [projection](../12_states/1_state.md#12_states/1_state::lem::projection) the data on $H_L$ are admissible. Each element of $A'$ has a lift through $T$ and the representative belongs to $H_L$. Apply [transfer](../12_states/1_state.md#12_states/1_state::lem::transfer) with $w=v$. Since $x$ centralizes all of $L$, it centralizes $q(D_L)$ as required in [certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate). $\blacksquare$

---

<a id="13_charges/6_decreases::lem::rescale"></a>`lem::rescale` << [13_charges/3_powers::def::family](3_powers.md#13_charges/3_powers::def::family), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Choosing the balls for the powers).**
In an admissible quotient, suppose on a subsequence that $T\subseteq C_Q(x)$, $\operatorname{ord}(x)\ge k\to\infty$, $k$ integral and $k=P^{o(1)}$. Let $(B_s')$ be increasing balls in $Q$ with $x\in B_a'$ for some $a>0$. Write $w=10\log k$. Suppose some $c\ge10kaw^6$ satisfies, with $F_0=h(B_a')$,

$$
 \begin{aligned}
 B_c'&\subseteq q(\Omega_{P^{100}}),&
 h(B_c')&=F_0+o(F_0),\\
 w^2+w\max_{1\ne z\in B_c'}h(C_Q(z)\cap B_c')&=o(F_0).
 \end{aligned}
$$

Then $V_s=B_{10kas}'$ gives a family for $T$ with $k$ labels and with $w^2+w\Gamma=o(F)$ and $h(V_{w^6})=F+o(F)$.

**Proof.**
Use $1,x,\ldots,x^{k-1}$, all distinct and contained in $V_{1/10}$, and apply [family](3_powers.md#13_charges/3_powers::def::family). Indeed $h(V_{1/10})\ge F_0$, $\Gamma=o(F_0)$ and $\log k=o(F_0)$. Moreover $F_0\le F\le h(V_{w^6})\le h(B_c')$, giving the two estimates. $\blacksquare$
