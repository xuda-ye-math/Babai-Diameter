---
namespace: 1_foundations/2_displacement
imports:
  - 1_notation.md
---

# Displacement and the choice of generators

The purpose of optimizing over generating sets is to control ball growth at every radius while retaining a lower bound on how far short conjugates can move a vector. All measures and norms in the regular representation use counting measure.

---

<a id="1_foundations/2_displacement::def::displacement"></a>`def::displacement` << [1_foundations/1_notation::def::balls](1_notation.md#1_foundations/1_notation::def::balls)

**Definition (Displacement balls).**
For a real orthogonal representation $U$ of $G$ and a vector $v$ let

$$
       \ell(g)=\|(U_g-I)v\|,\qquad V_s=\{g\in G:\ell(g)\le s\}.
$$

Unitarity gives $\ell(g^{-1})=\ell(g)$ and $\ell(gh)\le\ell(g)+\ell(h)$, so these sets form increasing balls. A nonidentity element may have displacement zero.

---

<a id="1_foundations/2_displacement::def::inverse_gap"></a>`def::inverse_gap` << [1_foundations/1_notation::def::diameter](1_notation.md#1_foundations/1_notation::def::diameter)

**Definition (Inverse displacement constant).**
For a nontrivial finite group $G$ use the real left regular representation $(U_g f)(x)=f(g^{-1}x)$ on the orthogonal complement of the constants. For a symmetric generating set $S$ containing $1$ put

$$
        D_0(S)^{-1}=\min_{\|w\|=1}\max_{s\in S}\|(U_s-I)w\|.
$$

Compactness gives a minimum, and an invariant unit vector in this space is impossible. The minimum is therefore positive.

---

<a id="1_foundations/2_displacement::lem::comparison"></a>`lem::comparison` << [def::inverse_gap](#1_foundations/2_displacement::def::inverse_gap), [1_foundations/1_notation::def::diameter](1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Comparison with diameter).**
For $X\ge\max(1,\log|G|)$ and every such $S$,

$$
              \sqrt 2 D_0(S)\le\Delta(G,S)\le 200X D_0(S).
$$

**Proof.**
Write $\Delta=\Delta(G,S)$. The average over $G$ of $U_g w$ vanishes for every unit vector in the representation. Hence the mean squared displacement is $2$. Each displacement is at most $\Delta$ times the largest generator displacement, proving the first inequality.

Since $D_0(S)^{-1}\le2$, the second inequality holds for $\Delta\le100X$. Otherwise let $b=\lfloor\Delta/(20X)\rfloor$. For some $0\le i\le\lceil2X\rceil$ one has $|B_{(i+1)b}|\le2|B_{ib}|$, since repeated doubling would exceed $|G|$. Put

$$
        f(g)=\min\{b,\max\{0,(i+1)b-|g|_S\}\}.
$$

The support lies in $B_{(i+1)b}$, and a translate by an element of maximal word length is disjoint from it, since $2(i+1)b<\Delta$. Therefore the support has size at most $|G|/2$. Subtracting the mean gives a vector $f_0$ with

$$
     \|f_0\|^2
     =\|f\|^2-\frac{(\sum_g f(g))^2}{|G|}
     \ge \tfrac12\|f\|^2\ge \tfrac12 b^2 |B_{ib}|.
$$

For $s\in S$ the difference $U_s f_0-f_0$ equals $U_s f-f$. Its absolute value is at most one at every point and it is supported on at most $4|B_{ib}|$ points. Consequently $D_0(S)^{-1}\le\sqrt8/b$. Since $b\ge\Delta/(25X)$, this suffices. $\blacksquare$

---

<a id="1_foundations/2_displacement::def::extremum"></a>`def::extremum` << [def::inverse_gap](#1_foundations/2_displacement::def::inverse_gap), [def::displacement](#1_foundations/2_displacement::def::displacement)

**Definition (Extremal generating set).**
Let $P$ be a nonabelian finite simple group. Write $B=\log|P|$. For fixed numbers $F_*>0$ and $L>0$ use the budget

$$
 F(A)=F_*+L\log\frac{B}{\log|A|}
$$

on symmetric generating sets $A$ containing $1$. Suppose that the maximum $\Lambda=\max_A D_0(A)e^{-F(A)}$ exceeds $1$, and choose a maximizing set $S$. Set

$$
 h=\log|S|,\qquad D=\lfloor e^{F(S)}\rfloor,\qquad
 D_+=\left\lceil\exp\big(\max_A F(A)\big)\right\rceil.
$$

Multiply a minimizing unit vector for $D_0(S)^{-1}$ by $D_0(S)$ to obtain $v$. Use its displacement balls. Then $S\subseteq V_1$ and $\|v\|=\Lambda e^{F(S)}\ge D$.

---

<a id="1_foundations/2_displacement::lem::growth"></a>`lem::growth` << [def::extremum](#1_foundations/2_displacement::def::extremum), [def::displacement](#1_foundations/2_displacement::def::displacement)

**Lemma (Uniform envelope for the balls).**
For an extremal generating set,

$$
              S=V_1,\qquad \log|V_s|\le h s^{1/L}\quad(s\ge1).
$$

**Proof.**
For $s\ge1$ the set $V_s$ contains $S$ and therefore generates $P$. Testing the inverse displacement constant with $v/\|v\|$ gives

$$
    \Lambda e^{F(V_s)}\ge D_0(V_s)\ge \|v\|/s
                          =\Lambda e^{F(S)}/s .
$$

Thus $L\log(\log|V_s|/h)\le\log s$. At $s=1$ equality of the sets follows from containment and equality of their sizes. $\blacksquare$

---

<a id="1_foundations/2_displacement::lem::movement"></a>`lem::movement` << [def::extremum](#1_foundations/2_displacement::def::extremum), [1_foundations/1_notation::def::scale](1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::diameter](1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (Movement by short conjugates).**
Assume $\log|P|\le X$. In the extremal setting, for every symmetric generating subset $S'\subseteq S$, every $1\ne x\in P$, and every vector $z$ in the representation of norm at most $\|v\|/4$, some $g$ satisfies

$$
       |g|_{S'}\le\lceil 2X\rceil,\qquad
       \|(U_{gxg^{-1}}-I)(v+z)\|\ge \frac{3D}{4D_+}.
$$

**Proof.**
By [normal_generation](1_notation.md#1_foundations/1_notation::lem::normal_generation) applied with $S'\cup\{1\}$, the indicated conjugates, their inverses and the identity form a generating set $Y$. We have $D_0(Y)\le\Lambda D_+$. Consequently the maximum displacement on this set is at least

$$
 \frac{\|v+z\|}{D_0(Y)}\ge\frac{3\|v\|}{4\Lambda D_+}
                 =\frac{3e^{F(S)}}{4D_+}\ge\frac{3D}{4D_+}.
$$

Inversion preserves displacement, so a conjugate achieves the bound. $\blacksquare$
