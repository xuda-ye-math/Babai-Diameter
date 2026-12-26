---
namespace: 2_models/1_window
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
---

# A displacement window and the projections it tests

For the use of short commutators and local actions in growth estimates see [Eberhard](../references.md#references::ref::Eberhard) and [Gupta](../references.md#references::ref::Gupta).

The input consists of one orthogonal representation and a displacement bound for short conjugates. A small auxiliary alphabet will allow random walks to reach an entire displacement ball. Throughout, $X$ tends to infinity with the parameters of [scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale). We use the operator and Hilbert–Schmidt norms<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>.

---

<a id="2_models/1_window::as::window"></a>`as::window` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)

**Assumption (Displacement window).**
Let $P$ be a nonabelian finite simple group with $\log |P|\le X$. Write $U$ for its action by orthogonal operators on a finite-dimensional real Hilbert space $\mathcal H$. With a vector $v$ define $\ell(g)=\|(U_g-I)v\|$ and $V_s=\{g:\ell(g)\le s\}$. A symmetric generating set $S$ containing the identity lies in $V_1$. Assume

$$
 1\le R\le DQ^{-1000},\qquad
 D\le D_+,\qquad \log D_+=O(u\log X),\qquad D\le\|v\|\le e^X .
$$

For every symmetric generating subset $S'\subseteq S$ containing the identity, every $x\ne1$ in $P$ and every $\|z\|\le\|v\|/4$, there is an $a$ of $S'$-length at most $\lceil2X\rceil$ such that

$$
       \|(U_{axa^{-1}}-I)(v+z)\|\ge\frac{3D}{4D_+}.
$$

In this chapter $x^a=axa^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$. For linear operators we write $[T,L]_{\rm add}=TL-LT$. Write $\beta_z(g)=(U_g-I)(v+z)$ and $\beta=\beta_0$.

---

<a id="2_models/1_window::def::alphabet"></a>`def::alphabet` << [as::window](#2_models/1_window::as::window)

**Definition (Auxiliary alphabet).**
An auxiliary alphabet is a symmetric set $\mathcal A\subseteq V_R$ containing a symmetric generating subset $S'\subseteq S$ with $1\in S'$, such that

$$
           |\mathcal A|\le20X,\qquad V_R\subseteq\mathcal A^{\lceil4X\rceil}.
$$

We write $|g|_{\mathcal A}$ for its word length. The cocycle identity

$$
        \beta_z(gh)=\beta_z(g)+U_g\beta_z(h)
$$

gives $\|\beta(g)\|\le R|g|_{\mathcal A}$.

---

<a id="2_models/1_window::lem::covering"></a>`lem::covering` << [as::window](#2_models/1_window::as::window), [def::alphabet](#2_models/1_window::def::alphabet)

**Lemma (Covering the whole window).**
An auxiliary alphabet exists.

**Proof.**
Starting with the trivial group, adjoin elements of $S$ that enlarge the generated subgroup. Each enlargement at least doubles its order. Adding inverses and the identity at the end gives a symmetric generating subset $S'$ with $|S'|\le2\lceil X/\log 2\rceil+1$.

Initialize $C=S'$ and $j=1$. If $y\in V_R\setminus C^{2j}$, the sets $C^j$ and $C^j y$ are disjoint by symmetry. Enlarge $C$ by $y,y^{-1}$ and increase $j$ by one. The new power contains both sets.

Before each such step $|C^j|\ge2^{j-1}$, so the process stops at $j\le1+X/\log 2$. For large $X$ this gives $2j\le4X$ and $|C|\le20X$. Take $\mathcal A=C$. $\blacksquare$

---

<a id="2_models/1_window::def::projections"></a>`def::projections` << [as::window](#2_models/1_window::as::window), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Admissible and separating projections).**
Fix an integer $10^5\le r\le X^2$. An admissible projection is a nonzero real orthogonal projection $E$ on $\mathcal H$ satisfying

$$
    \operatorname{rank}E<r,\qquad
    \max_{g\in V_R}\|[E,U_g]_{\rm add}\|\le Q^{-6}.
$$

Call it separating if on the complexification we have

$$
     \|E(U_x-\lambda I)E\|>10^{-4}
                 \quad (1\ne x\in V_R,\ |\lambda|=1).
$$

All norms of real operators are unchanged by complexification.

---

<a id="2_models/1_window::as::failure"></a>`as::failure` << [as::window](#2_models/1_window::as::window), [def::alphabet](#2_models/1_window::def::alphabet), [def::projections](#2_models/1_window::def::projections)

**Assumption (Failure of separation at rank $r$).**
In the displacement window fix an auxiliary alphabet and a rank parameter $r$ as above. No admissible projection is separating. This includes the possibility that there are no admissible projections.

---

<a id="2_models/1_window::def::depth"></a>`def::depth` << [as::window](#2_models/1_window::as::window)

**Definition (Number of commutator steps).**
Set $I_0=\lceil\sqrt{u\log X}\rceil$. Then $\log X=o(I_0)$ and $I_0=o(u)$, so $4^{I_0}=Q^{o(1)}$.

---

<a id="2_models/1_window::lem::witnesses"></a>`lem::witnesses` << [as::window](#2_models/1_window::as::window), [as::failure](#2_models/1_window::as::failure), [def::alphabet](#2_models/1_window::def::alphabet), [def::projections](#2_models/1_window::def::projections), [def::depth](#2_models/1_window::def::depth)

**Lemma (Common witnesses).**
Under failure of separation there exist nonidentity elements $x_0,\ldots,x_{I_0}$ and elements $h_0,\ldots,h_{I_0-1}$ such that

$$
 \begin{gathered}
  x_{i+1}=[x_i,x_i^{h_i}],\qquad
  |h_i|_{\mathcal A}\le\lceil2X\rceil,\qquad
  |x_i|_{\mathcal A}\le Q^2,\\
        \|(U_{x_i}-I)E\|\le 2Q^{-1}
                        \quad\text{for every admissible }E .
 \end{gathered}
$$

The length and projection bounds also hold for $x_{I_0}$.

**Proof.**
For each admissible $E$, a word of length at most $Q^2$ has commutator norm with $E$ at most $Q^{-4}$. This follows by telescoping over the letters of $\mathcal A$.

**Choosing a list.** Starting with the empty list, append an admissible $E_j$ if there is a $w_j$ of length at most $Q^2$ satisfying

$$
    \|(U_{w_j}-I)E_k\|\le Q^{-2}\quad(k<j),
        \qquad \|(U_{w_j}-I)E_j\|>Q^{-1}.
$$

The list has fewer than $\lceil2X\rceil$ entries. Indeed, form all products of the first $\lceil2X\rceil$ witnesses taken or omitted in increasing order. Cancel a common prefix of two different choices. At the first differing index $j$, the displacement on $E_j$ exceeds $Q^{-1}$. The two suffixes together change the comparison by at most $2\lceil2X\rceil Q^{-2}$, using

$$
      \|(U_{ab}-I)E\|\le\|(U_a-I)E\|+\|(U_b-I)E\|.
$$

All products would be distinct, contradicting $2^{\lceil2X\rceil}>e^X$. At termination, a word of length at most $Q^2$ moving each listed projection by at most $Q^{-2}$ moves every admissible projection by at most $Q^{-1}$.

**Improving one witness.** By failure of separation, each listed projection $E$ has a nonidentity witness $x\in V_R$ whose compression is within $10^{-4}$ of a unit scalar. Its length is at most $\lceil4X\rceil$. Whenever two input elements are nonidentity, [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) applied with $S'$ lets us conjugate the second by an element of length at most $\lceil2X\rceil$ so that the commutator is nonidentity.

For each admissible $E$ put $a(g)=\min_{|\lambda|=1}\|(U_g-\lambda I)E\|$. For words of length at most $Q^2$,

$$
 a(x^g)\le a(x)+2Q^{-4},\qquad
 \|(U_{[x,y]}-I)E\|\le2a(x)a(y)+O(Q^{-4}).
$$

The first inequality moves $E$ past $U_g^*$. For the second write $U_{[x,y]}-I=(U_xU_y-U_yU_x)U_x^*U_y^*$. Move $E$ past the last two factors. Subtract a minimizing scalar from each operator in the additive commutator. In either product, inserting $E$ between the factors costs at most $2Q^{-4}$ since the off-diagonal blocks have norm at most $Q^{-4}$.

The witness for $E$ has $a(x)\le2\cdot10^{-4}$ by the same off-diagonal bound. Repeated commutation with a short conjugate thus gives full displacement at most $Q^{-3}$ in $O(\log u)$ steps. Indeed, with $b_0=2\cdot10^{-4}$ and $b_j$ the displacement after $j\ge1$ steps, induction gives

$$
 b_{j+1}\le2b_j^2+C Q^{-4},\qquad
 b_j\le (3b_0)^{2^j}/3+2C Q^{-4}
$$

for an absolute $C$ and large $X$.

**Combining the witnesses.** Use a balanced binary tree on the resulting elements. At each merge take a nonidentity commutator with a short conjugate of the second input. Since $a(g)\le2$, displacement at most $b$ on either input gives output displacement at most $4b+O(Q^{-4})$ on the same projection.

The depth is at most $\lceil\log_2\lceil2X\rceil\rceil$, so the root $x_0$ has displacement at most $Q^{-2}$ on all listed projections. If there are none, use any nonidentity letter of $S'$.

The length at each merge or improvement is at most four times the previous maximum plus $4\lceil2X\rceil$. The depth bounds give length $X^{O(1)}$ through the root. By termination of the list construction, $x_0$ moves all admissible projections by at most $Q^{-1}$. Form the stated $I_0$ further commutators, again choosing nonidentity outputs. The quadratic estimate preserves the bound $2Q^{-1}$. All lengths are at most $4^{I_0}X^{O(1)}<Q^2$ by [depth](#2_models/1_window::def::depth), including the intermediate products, as required above. $\blacksquare$
