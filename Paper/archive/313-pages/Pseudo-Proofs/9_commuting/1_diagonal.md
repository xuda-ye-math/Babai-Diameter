---
namespace: 9_commuting/1_diagonal
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/2_blocks.md
---

# A rank bound for commuting elements

We use the operator and Hilbert–Schmidt norms<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>. Diagonal approximation bounds the dimension needed to encode a commuting set, even with a nonuniform state.

---

<a id="9_commuting/1_diagonal::lem::vectors"></a>`lem::vectors` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Packing unit vectors).**
Let $d\ge1$ be an integer and $0\le z\le1/4$. Suppose $m\ge1$ complex unit vectors span a space of dimension at most $d$ and their distinct pairs have inner products of absolute value at most $z$. Then

$$
                  \log m\ll(1+dz^2)\log(2d).
$$

**Proof.**
Take $l=\max(1,\lceil20dz^2\rceil)$ and put $N=\binom{d+l-1}{l}$. The Gram matrix of the $l$-fold tensor powers has rank at most $N$ since these tensors are symmetric. It has trace $m$ and squared Hilbert–Schmidt norm at most $m+m^2z^{2l}$. Cauchy–Schwarz on its eigenvalues and the binomial estimate give

$$
 \frac1m+z^{2l}\ge\frac1N,\qquad
 N z^{2l}\le\left(\frac{e(d+l)z^2}{l}\right)^l
            \le(e/20+e/16)^l<1/2 .
$$

Hence $m\le2N$. Now $\log(2N)\ll l\log(2d)$, as claimed. $\blacksquare$

---

<a id="9_commuting/1_diagonal::cor::gram"></a>`cor::gram` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Corollary (A rank bound with a state).**
Let $A$ be a nonempty pairwise commuting subset of a group. For sufficiently large $D$ take a local unitary model of dimension $d\le D^4$ and error $\delta\le D^{-100}$ on a domain containing $A\cup A^2\cup A^{-1}A$. If a state $\omega$ and $0\le u\le1/5$ satisfy

$$
        |\operatorname{tr}(\omega\pi(x^{-1}y))|\le u
                   \qquad(x,y\in A,\ x\ne y),
$$

then $\log |A|\ll(1+du^2)\log(2d)$.

**Proof.**
Take diagonal approximations $D_x$ of error $D^{-25}$ from [diagonal_approximation](../4_sections/2_blocks.md#4_sections/2_blocks::lem::diagonal_approximation). The matrices $D_x\omega^{1/2}$ are Hilbert–Schmidt unit vectors spanning a space of dimension at most $d$, since right multiplication is linear on the diagonal matrices. For distinct $x,y\in A$ the corresponding vectors have inner product of modulus at most $z=u+2D^{-25}+\delta\le1/4$ by the model error and the operator approximation.

Apply [vectors](#9_commuting/1_diagonal::lem::vectors) and use $dz^2\ll du^2+1$ since $d\le D^4$. $\blacksquare$
