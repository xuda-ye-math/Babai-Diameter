---
namespace: 3_support/1_subspaces
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
---

# Intersections after a short conjugation

---

<a id="3_support/1_subspaces::as::natural"></a>`as::natural` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Assumption (Natural module).**
Let $P$ be a classical simple group of sufficiently large natural dimension $a$. Let $V$ be its natural module over the scalar field of the cover. Fix a symmetric generating set containing $1$ and use word balls $B_s$. Put

$$
                  H(s)=\log|B_s|,\qquad t_0=40(2a^2+1)a^2 .
$$

A word acts on subspaces by any lift to the cover. Scalars do not affect that action.

---

<a id="3_support/1_subspaces::lem::walk"></a>`lem::walk` << [as::natural](#3_support/1_subspaces::as::natural)

**Lemma (Average intersection).**
There is a distribution of words $g$ of length at most $t_0$ for which

$$
             \mathbb E\dim(gU\cap W)\le 2\dim U\dim W/a
$$

for all subspaces $U,W$ of $V$. The same distribution works for the inverse action, the dual action and its inverse.

**Proof.**
Select lifts of letters forming a basis for the span of the lifted alphabet. Adjoin the inverses and the identity, giving a symmetric list of size $m\le2a^2+1$. A subspace stable under the list is stable under all lifts, so this list acts irreducibly. Take independent uniform steps from the list.

For a fixed $U$ of dimension $d>0$, let $g_j$ be the product after $j$ steps and put

$$
 f_j(W)=\mathbb E\dim(g_jU\cap W),\qquad
 M_j(c)=\max_W \big(f_j(W)-c\dim W\big).
$$

The dimension formula gives

$$
 f_j(A+B)+f_j(A\cap B)\ge f_j(A)+f_j(B).
$$

This also holds with $c\dim W$ subtracted. Averaging $f_j(t^{-1}W)$ over one letter $t$ gives $f_{j+1}(W)$. Thus $M_j(c)$ is nonincreasing in $j$ and nonnegative.

As a function of $c$ it is the maximum of $a+1$ lines of distinct integer slopes, one per dimension. Consider the $2a+1$ grid points

$$
          c_i=d/a+id/(2a^2)\quad(0\le i\le2a),
            \qquad \eta=d/(6a^2).
$$

At least $a+1$ of them are farther than $\eta$ from every breakpoint since there are at most $a$ breakpoints and the spacing is $3\eta$. At any such $c_i$, all subspaces within strictly less than $\eta$ of the maximum have the same dimension. Indeed the top line persists to distance $\eta$ on both sides, and the other slopes differ by at least one.

Suppose $M_{j+1}(2d/a)>0$. For any grid point $c_i$ away from the breakpoints of $M_j$, choose $W$ attaining $M_{j+1}(c_i)$. It is nonzero and proper, since the value there is positive. If

$$
                   M_j(c_i)-M_{j+1}(c_i)<\eta/(3m),
$$

every $t^{-1}W$, including $W$, is within $\eta/3$ of the maximum at step $j$. Some $t^{-1}W$ differs from $W$ by irreducibility. Their sum is within $2\eta/3$ by the dimension inequality, contradicting its larger dimension.

Until the desired maximum vanishes, the sum over the grid therefore drops by at least $(a+1)d/(18ma^2)$ per step. It starts at most $(2a+1)d$, so $40ma^2$ steps suffice. The case $d=0$ is immediate. Take $t_0$ steps for every $U$. The dual list is also irreducible, by taking annihilators, and inversion preserves the walk law. $\blacksquare$

---

<a id="3_support/1_subspaces::lem::amplify"></a>`lem::amplify` << [as::natural](#3_support/1_subspaces::as::natural), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Lemma (Increasing the support).**
If $B_1$ contains a nonidentity element of support at most $\delta a$, then some $x\in B_{a(1+2t_0)}$ satisfies

$$
                          \delta a<p(x)\le2\delta a .
$$

**Proof.**
Take a rescaled lift $Y$ of the given element with $r=\operatorname{rank}(Y-I)\le\delta a$. Start at $D=I$. Write $U_D,W_D$ for the image and row space of $D-I$, and similarly for other matrices. Whenever $R=\operatorname{rank}(D-I)\le\delta a$, multiply $D$ by $Z=gYg^{-1}$. Then

$$
 \operatorname{rank}(DZ-I)\ge
 R+r-\dim(U_D\cap U_Z)-\dim(W_D\cap W_Z).
$$

Indeed the map $v\mapsto((D-I)v,(Z-I)v)$ has rank $R+r-\dim(W_D\cap W_Z)$. On its image apply $(u,w)\mapsto u+Dw$. The kernel has dimension at most $\dim(U_D\cap DU_Z)=\dim(U_D\cap U_Z)$ since $D$ preserves $U_D$.

By [walk](#3_support/1_subspaces::lem::walk) the expected total loss is at most $4Rr/a<r$. Some word therefore increases the rank strictly. The new rank is at most $R+r\le2\delta a<a/2$, so it still equals the projective support. Stop at the first crossing of $\delta a$, after at most $a$ multiplications. $\blacksquare$
