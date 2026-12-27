---
namespace: 9_commuting/1_diagonal
imports:
  - ../1_foundations/1_notation.md
---

# A common diagonal approximation

We use the operator and Hilbert–Schmidt norms<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>. The scale in the approximation can be chosen independently of the order of the group. The number of matrices in the family will play no role in the error bound.

---

<a id="9_commuting/1_diagonal::lem::simultaneous"></a>`lem::simultaneous` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Simultaneous approximation).**
Let $A$ be any nonempty pairwise commuting set in a group and let $\pi$ be a local unitary model of dimension $d$ and error at most $\delta$ whose domain includes $A\cup A^2$. Suppose $t>0$ and

$$
       b=4d^2\delta/t<1,\qquad 6d b^2\le 2\delta .
$$

In a single orthonormal basis there are diagonal unitaries $D_x$ for $x\in A$ with

$$
                  \|\pi(x)-D_x\|\le t+d(b+b^2).
$$

In particular, for any sufficiently large real $D$, if $d\le D^4$ and $\delta\le D^{-100}$, the right side can be taken to be $D^{-25}$.

**Proof.**
Every pair of the original unitaries has additive commutator of norm at most $2\delta$, by comparing the two multiplication orders with $\pi(xy)$. Split the space orthogonally, maintaining on each current block one unitary for every $x\in A$.

If a current unitary $W$ has distance greater than $t$ from every scalar unitary on its block, join eigenvalues of $W$ at chordal distance at most $t/d$. This graph is disconnected, since otherwise each eigenvalue would be within distance $t$ of any fixed one along a path with at most $d-1$ edges. Separate one component from the rest, taking the whole eigenspace for each eigenvalue.

Suppose the current bound on additive commutators is $a\le4\delta$. In an eigenbasis of $W$, every entry of any current unitary across the split has modulus at most $da/t$. Each of the two off-diagonal blocks thus has norm at most $b$. For either diagonal compression $M$, unitarity before the split gives

$$
               (1-b^2)I\preceq M^*M\preceq I .
$$

Replacing $M$ by its unitary polar factor costs at most $1-\sqrt{1-b^2}\le b^2$. Compressing a commutator omits two products of off-diagonal blocks, of norm at most $b^2$ each. Replacing both compressed matrices by their polar factors then costs at most $4b^2$ in the commutator. The new bound is $a+6b^2$.

At most $d-1$ splits are possible, so the bound $4\delta$ holds throughout. At each split the off-diagonal part has norm at most $b$ and the polar corrections together have norm at most $b^2$. At termination approximate each remaining unitary by a scalar unitary within $t$. Any orthonormal bases in these final blocks give the claimed approximation. For the last assertion take $t=D^{-32}$. Then $b\le4D^{-60}$ and $6d b^2/\delta\le96D^{-16}$ when $\delta>0$. The case $\delta=0$ follows by the same construction with $b=0$. $\blacksquare$

---

<a id="9_commuting/1_diagonal::cor::packing"></a>`cor::packing` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Corollary (Packing the phases).**
Suppose $A$ and $\pi$ satisfy the last assertion of [simultaneous](#9_commuting/1_diagonal::lem::simultaneous) and the domain includes $A^{-1}A$. If $\|\pi(w)-I\|\ge c>0$ for every $1\ne w\in A^{-1}A$, with $c$ fixed, then $\log|A|\ll_c d$. In particular one may take $c=\sqrt{2\alpha}$ under the trace bound $\operatorname{Re}\operatorname{tr}\pi(w)\le(1-\alpha)d$ with fixed $\alpha>0$.

**Proof.**
For distinct $x,y$ we have

$$
       \|D_x-D_y\|\ge \|\pi(x^{-1}y)-I\|-2D^{-25}-\delta\ge c/2
$$

for large $D$. Divide the unit circle into $O_c(1)$ arcs of diameter less than $c/2$. The choices of arcs for the $d$ diagonal entries identify $x$. The trace assertion follows from

$$
 \|\pi(w)-I\|^2\ge d^{-1}\|\pi(w)-I\|_2^2
             =2-2d^{-1}\operatorname{Re}\operatorname{tr}\pi(w).
 \qquad\blacksquare
$$

---

<a id="9_commuting/1_diagonal::cor::gram"></a>`cor::gram` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Corollary (A rank bound with a state).**
In the setting of the last assertion of [simultaneous](#9_commuting/1_diagonal::lem::simultaneous), suppose the domain includes $A^{-1}A$. If a state $\omega$ and $0\le u\le1/5$ satisfy

$$
        |\operatorname{tr}(\omega\pi(x^{-1}y))|\le u
                   \qquad(x,y\in A,\ x\ne y),
$$

then $\log |A|\ll(1+du^2)\log(2d)$.

**Proof.**
The matrices $D_x\omega^{1/2}$ are Hilbert–Schmidt unit vectors spanning a space of dimension at most $d$, since right multiplication is linear on the diagonal matrices. For distinct $x,y\in A$ the corresponding vectors have inner product of modulus at most $z=u+2D^{-25}+\delta\le1/4$ by the model error and the operator approximation.

Take $l=\max(1,\lceil20d z^2\rceil)$ and put $N=\binom{d+l-1}{l}$. The Gram matrix of their $l$-fold tensor powers has rank at most $N$ since the powers are symmetric. Its trace is $|A|$ and its squared Hilbert–Schmidt norm is at most $|A|+|A|^2z^{2l}$. Cauchy–Schwarz on the eigenvalues gives

$$
 \frac1{|A|}+z^{2l}\ge\frac1N,\qquad
 N z^{2l}\le\left(\frac{e(d+l)z^2}{l}\right)^l
            \le(e/20+e/16)^l<1/2 .
$$

Thus $|A|\le 2N$. Since $d\le D^4$, we have $l\ll 1+du^2$ and $\log(2N)\ll l\log(2d)$, as required. $\blacksquare$
