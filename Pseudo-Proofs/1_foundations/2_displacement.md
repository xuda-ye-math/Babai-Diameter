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

<a id="1_foundations/2_displacement::def::regular"></a>`def::regular` << [1_foundations/1_notation::def::diameter](1_notation.md#1_foundations/1_notation::def::diameter)

**Definition (Left translations).**
Write $U_g f(x)=f(g^{-1}x)$ on $\ell^2(G)$ over the reals, with its complexification when needed. Both the full space and the orthogonal complement of the constants carry this orthogonal action. For a symmetric generating set $S$ containing $1$ we use $|\cdot|_S$ for word length.

---

<a id="1_foundations/2_displacement::lem::cutoff"></a>`lem::cutoff` << [def::regular](#1_foundations/2_displacement::def::regular), [1_foundations/1_notation::def::diameter](1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (A vector supported near the identity before centering).**
Let $L,b\ge1$ be integers with $2Lb<\Delta(G,S)$ and $\log|B_{Lb}|<L\log2$. There is a unit vector $w$ orthogonal to the constants such that

$$
 \max_{s\in S}\|(U_s-I)w\|\le3/b,\qquad
 \|(U_g-I)w\|<1\ \Longrightarrow\ |g|_S\le2Lb .
$$

On the full space there is also a nonnegative vector $v$ supported on $B_{Lb}$ with $\|v\|\ge b/2$ and $\|(U_s-I)v\|\le1$ for every $s\in S$.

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

Each letter changes $f$ by at most one at each point and on at most $4|B_{jb}|$ points. Hence $v=f/(2\sqrt{|B_{jb}|})$ has all the asserted properties. The displayed lower bound for $\|f-\bar f\|$ gives $\|(U_s-I)w\|\le 2\sqrt 2/b$. A disjoint translate changes $f$ by $\sqrt2\|f\|$ in norm, proving the implication. $\blacksquare$
