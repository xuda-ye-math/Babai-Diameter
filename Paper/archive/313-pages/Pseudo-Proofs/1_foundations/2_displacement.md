---
namespace: 1_foundations/2_displacement
imports:
  - 1_notation.md
---

# Displacement and diameter

All measures and norms in the regular representation use counting measure.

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

<a id="1_foundations/2_displacement::lem::cutoff"></a>`lem::cutoff` << [def::inverse_gap](#1_foundations/2_displacement::def::inverse_gap), [1_foundations/1_notation::def::diameter](1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (A vector supported near the identity before centering).**
Let $L,b\ge1$ be integers with $2Lb<\Delta(G,S)$ and $\log|B_{Lb}|<L\log2$. There is a unit vector $w$ orthogonal to the constants such that

$$
 \max_{s\in S}\|(U_s-I)w\|\le3/b,\qquad
 \|(U_g-I)w\|<1\ \Longrightarrow\ |g|_S\le2Lb .
$$

**Proof.**
Some $0\le j<L$ satisfies $|B_{(j+1)b}|\le2|B_{jb}|$ by repeated doubling. Put

$$
 f(g)=\min\{b,\max\{0,(j+1)b-|g|_S\}\},\qquad
 w=(f-\bar f)/\|f-\bar f\|,
$$

where $\bar f$ denotes the constant mean. The support is disjoint from its left translate by any element of length greater than $2Lb$. Since such an element exists, the support has at most half the points of $G$. By Cauchy–Schwarz,

$$
       \|f-\bar f\|^2\ge\tfrac12\|f\|^2\ge b^2|B_{jb}|/2.
$$

Each letter changes $f$ by at most one at each point and on at most $4|B_{jb}|$ points. Thus the first bound holds. A disjoint translate changes $f$ by $\sqrt2\|f\|$ in norm, proving the implication. $\blacksquare$

---

<a id="1_foundations/2_displacement::lem::comparison"></a>`lem::comparison` << [def::inverse_gap](#1_foundations/2_displacement::def::inverse_gap), [1_foundations/1_notation::def::diameter](1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Comparison with diameter).**
For $X\ge\max(1,\log|G|)$ and every such $S$,

$$
              \sqrt 2 D_0(S)\le\Delta(G,S)\le 200X D_0(S).
$$

**Proof.**
Write $\Delta=\Delta(G,S)$. The average over $G$ of $U_g w$ vanishes for every unit vector in the representation. Hence the mean squared displacement is $2$. Each displacement is at most $\Delta$ times the largest generator displacement, proving the first inequality.

Since $D_0(S)^{-1}\le2$, the second inequality holds for $\Delta\le100X$. Otherwise let $b=\lfloor\Delta/(20X)\rfloor$. Take $L=\lceil2X\rceil$. Then $2Lb\le 6Xb<\Delta$ and $\log|B_{Lb}|\le X<L\log2$. By [cutoff](#1_foundations/2_displacement::lem::cutoff), $D_0(S)^{-1}\le3/b$. Since $b\ge\Delta/(25X)$, this suffices. $\blacksquare$
