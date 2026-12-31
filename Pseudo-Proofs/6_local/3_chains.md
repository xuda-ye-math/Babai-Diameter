---
namespace: 6_local/3_chains
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - 2_trace.md
---

# Short centralizer chains

The arguments in this module apply to arbitrary finite groups and increasing balls<sup>[balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)</sup>. The balls need not generate the group. We first bound the depth of an adaptive sequence of binary tests. We then encode witnesses to strict centralizer inclusions by vectors in a matrix space.

---

<a id="6_local/3_chains::lem::binary_tests"></a>`lem::binary_tests` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Adaptive binary tests).**
In a complex space of dimension $D$, let $T_{b_{<i}}$ be a Hermitian contraction for each prefix $b_{<i}=(b_1,\ldots,b_{i-1})$ of a sign sequence of length $m$. Suppose that to every $b\in\{-1,1\}^m$ we can assign a unit vector $v_b$ satisfying

$$
       b_i\langle v_b,T_{b_{<i}}v_b\rangle\ge\delta>0
                                          \qquad(1\le i\le m).
$$

Then $m\le2\delta^{-2}\log D$.

**Proof.**
For each prefix $a$ of length $i$ let $A_a$ be the uniform average of the states $v_bv_b^*$ over the leaves extending $a$. The two child states at an internal node satisfy

$$
 A_a=(A_{a+}+A_{a-})/2,\qquad
 \operatorname{tr}(T_a A_{a+})-\operatorname{tr}(T_a A_{a-})\ge2\delta .
$$

Thus both test values differ from the parent value by at least $\delta$. Apply part 1 of [binary](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::binary) to these two states with the test at this node. It gives

$$
 S(A_a)-\tfrac12\big(S(A_{a+})+S(A_{a-})\big)\ge\delta^2/2 .
$$

Average uniformly over the prefixes at each depth and sum from depth $0$ through $m-1$. The intermediate entropies cancel, the leaf states are pure and the root entropy is at most $\log D$ by [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement). Hence $m\delta^2/2\le\log D$. $\blacksquare$

---

<a id="6_local/3_chains::lem::short_chain"></a>`lem::short_chain` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [6_local/2_trace::def::trace_gap](2_trace.md#6_local/2_trace::def::trace_gap)

**Lemma (Ordinary centralizers in a short ball).**
Let a local unitary model $\pi$ on $V_R$ have dimension $d$, trace gap $0<\gamma<1$ and error at most $\omega$ with $100\omega\le\gamma$. Suppose $u,v\ge1$ and $m$ successive strict drops of

$$
             V_v\cap\bigcap_{j\le i} C_G(x_j),
                              \qquad x_j\in V_u ,
$$

are witnessed, starting at $V_v$. If $R\ge 2u+4mv$, then

$$
                    m\le256\gamma^{-2}\log d .
$$

In particular, if $m_0=\lceil10^4\gamma^{-2}\log(2d)\rceil$ and $R\ge10(u+m_0v)$, there are fewer than $m_0$ strict drops. This also holds when the candidate set $V_v$ is replaced by a subset.

**Proof.**

Keep only the $m$ tests giving strict drops and renumber them. We can choose $y_i\in V_v$ with $[x_i,y_i]\ne1$ and $[x_j,y_i]=1$ for $j<i$. Deleting tests preserves these witnesses. The same selection works for strict drops inside any subset of $V_v$.

For a sign sequence $b$ put $e_i=(1+b_i)/2$ and define

$$
      w_b=y_m^{e_m}\cdots y_1^{e_1},\qquad
      v_b=d^{-1/2}\pi(w_b),\qquad
      a_i=y_{i-1}^{e_{i-1}}\cdots y_1^{e_1} .
$$

Here $a_1=1$. In the Hilbert–Schmidt space of dimension $d^2$, $v_b$ is a unit vector. The element $a_i$ is determined by $b_{<i}$. Since all $y_j$ for $j>i$ commute with $x_i$,

$$
         [x_i,w_b a_i^{-1}]=1\quad\Longleftrightarrow\quad b_i=-1.
$$

Define operators

$$
    L_i(A)=\tfrac12\big(\pi(x_i)A-A\pi(x_i)\big),\qquad
    R_i(A)=A\pi(a_i)^*,\qquad
    T_{b_{<i}}=R_i^*L_i^* L_i R_i-(\gamma/4) I .
$$

The first is contractive and the second is unitary. Hence $T_{b_{<i}}$ is a Hermitian contraction. Put $z=w_b a_i^{-1}$. Replacing $R_i v_b$ by $\pi(z)/\sqrt d$ costs at most $\omega$ in Hilbert–Schmidt norm. Multiplying the additive commutator on the right by $\pi(x_i)^*\pi(z)^*$ preserves its norm. In the resulting four-factor product the group commutator costs at most $3\omega/2$ after division by $2\sqrt d$. Every product used lies in $V_{2u+4mv}$. Both norms being compared are at most one. On squaring we obtain

$$
 \left|\|L_i R_i v_b\|_2^2-
      \tfrac12\big(1-d^{-1}\operatorname{Re}\operatorname{tr}\pi([x_i,z])\big)
                  \right|\le 5\omega .
$$

The subtracted expression equals zero for $b_i=-1$ and is at least $\gamma/2$ otherwise. Subtracting $\gamma/4$ from the quadratic form therefore gives signed margin at least $\gamma/8$. By [binary_tests](#6_local/3_chains::lem::binary_tests),

$$
               m\le2(8/\gamma)^2\log(d^2)=256\gamma^{-2}\log d .
$$

Applying this to the first $m_0$ strict drops proves the last assertion. $\blacksquare$

---

<a id="6_local/3_chains::lem::orbit_tests"></a>`lem::orbit_tests` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Testing a conjugacy orbit).**
In a finite group $G$ take $1\in S=S^{-1}$, sets $A,C\subseteq G$ and integers $m,L\ge1$. Write $A^D=\{gag^{-1}:a\in A,\ g\in D\}$. Assume that intersecting $C$ successively with centralizers of elements of $A^{S^m}$ gives fewer than $m$ strict drops, in any order.

There is a list of fewer than $m$ elements of $A^{S^m}$ with the following property. If $y$ commutes with the list and $y^{S^L}\subseteq C$, then $y$ commutes with $A^{S^L}$. If in addition

$$
          h\big((\{1\}\cup A^{S^L})^L\big)<L\log2,
$$

then every such $y$ commutes with $A^{\langle S\rangle}$, even when $A$ is not contained in $\langle S\rangle$. The displayed condition holds in particular if $\log|G|<L\log2$.

**Proof.**
Put $E_j=C\cap C_G(A^{S^j})$, with $C_G$ denoting the pointwise centralizer. The $m$ transitions from $E_0$ through $E_m$ cannot all be strict, since each strict transition would supply a new test and a witness passing all earlier tests. Choose $j<m$ with $E_j=E_{j+1}$. Test the members of $A^{S^j}$ one at a time on $C$, keeping only those causing a strict drop. This gives the required list for membership in $E_j$ within $C$.

If $z\in E_j$ and $s\in S$ with $z^s\in C$, then $z^s\in E_j$. Indeed $z\in E_{j+1}$ and $[z^s,a^g]=[z,a^{s^{-1}g}]^s$ for $a\in A$, $g\in S^j$. Thus every $y$ as above passing the list satisfies $y^{S^L}\subseteq E_j$. Moving the conjugations back proves the first assertion.

If the subgroups $\langle A^{S^i}\rangle$ strictly increase through all $L$ steps, choose at each step one new generator outside the preceding subgroup. As in [short_closure](../1_foundations/1_notation.md#1_foundations/1_notation::lem::short_closure), taking or omitting each in turn gives $2^L$ distinct products in the displayed set. Thus under the extra condition two consecutive subgroups agree. The common subgroup is invariant under $S$ and contains the full orbit. $\blacksquare$
