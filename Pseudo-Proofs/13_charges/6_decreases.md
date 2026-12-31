---
namespace: 13_charges/6_decreases
imports:
  - ../1_foundations/1_notation.md
  - ../10_scales/1_parameters.md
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

---

<a id="13_charges/6_decreases::lem::centralizer_interval"></a>`lem::centralizer_interval` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [13_charges/3_powers::def::family](3_powers.md#13_charges/3_powers::def::family), [def::cost](#13_charges/6_decreases::def::cost)

**Lemma (One interval for the table, the order test and the powers).**
In an admissible quotient let $(V_t)$ be increasing balls. Put

$$
 \Gamma_V(t)=\max_{1\ne y\in V_t}h(C_Q(y)\cap V_t),
 \qquad u_i=a z^{100i},\qquad N=\lceil2\sqrt z\rceil ,
$$

with empty maximum zero. Suppose $a>0$, $z\to\infty$, $z^2=o(h_0)$, $\log z=o(\log P)$ and

$$
        h_0\le h(V_a)\le h(V_{u_N})\le2h_0,\qquad
        \Gamma_V(a)\gg h_0/z>0 .
$$

1. For all sufficiently large indices there are consecutive endpoints $u,u_+=z^{100}u$ on this grid with

   $$
      g=\Gamma_V(u)\gg h_0/z,\qquad
      \Gamma_V(u_+)\le2g,\qquad
      h(V_{u_+})-h(V_u)\le h_0/\sqrt z .
   $$

   Fix any $1\ne y\in V_u$ attaining $g$, put $T=C_Q(y)\cap V_u$ and let $\beta=\log(2h_0/g)$. Then $0\le\beta\le\log z+O(1)$.

2. Along any subsequence with $\beta\to\infty$, take $k=\lfloor e^{\beta/10^5}\rfloor$ and $w_0=2000\log k$. We have $\log k\gg\beta$, $k\ll z^{1/10^5}$ and

   $$
      4uk^{300}w_0^6\le u_+,\qquad k^{12}=o(h_0),\qquad
      h(V_{u_+})-h(V_u)+\Gamma_V(u_+)=o(h_0/k).
   $$

3. On this subsequence, if $\operatorname{ord}(y)\ge k$ and $V_{u_+}\subseteq q(\Omega_{P^{100}})$, the powers of $y$ give a family for this $T$ with the bounds on families in [cost](#13_charges/6_decreases::def::cost).

**Proof.**

1. **Two monotone quantities.** At most $\sqrt z$ intervals have increment of $h(V_t)$ greater than $h_0/\sqrt z$. Both the tests and the intersections defining $\Gamma_V$ increase with the radius. Its ratio between the last and first endpoints is $O(z)$, so at most $O(\log z)$ intervals have ratio greater than two. Together these exceptions number less than $N$. On any remaining interval, $\Gamma_V(a)\le g\le2h_0$ also gives the bounds on $\beta$.

2. **Room for the order test.** We have $\beta/10^5-\log2\le\log k\le\beta/10^5$. Thus $k^{300}w_0^6\ll z^{.003}(\log z)^6=o(z^{100})$ and $k^{12}=o(h_0)$. The last estimate in the statement of part 2 follows from part 1 since

   $$
      k/\sqrt z=o(1),\qquad kg/h_0=2k e^{-\beta}=o(1).
   $$

3. **Powers of the selected element.** Here $k=P^{o(1)}$ and $w=10\log k\le w_0$. By part 2,

   $$
     10kuw^6\le u_+,\qquad
     w^2+w\Gamma_V(u_+)=o(h_0),\qquad
     h(V_{u_+})=h(V_u)+o(h_0).
   $$

   Apply [rescale](#13_charges/6_decreases::lem::rescale) with endpoints $u,u_+$ to the actual table $T\subseteq C_Q(y)$. $\blacksquare$
