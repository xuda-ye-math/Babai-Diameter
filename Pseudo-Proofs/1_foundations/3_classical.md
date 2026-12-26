---
namespace: 1_foundations/3_classical
imports:
  - 1_notation.md
---

# Classical groups and representation degrees

---

<a id="1_foundations/3_classical::def::support"></a>`def::support`

**Definition (Projective support).**
For a classical simple group $P$ use the natural cover $\widetilde P$ of type $\mathrm{SL},\mathrm{SU},\mathrm{Sp}$ or $\Omega$ on a vector space of dimension $a$ over its full scalar field. Use the symplectic realization in odd orthogonal dimension in even characteristic. We use these descriptions only for $a$ larger than an absolute constant. By [Wilson](../references.md#references::ref::Wilson) the action is irreducible, the kernel consists of scalars and $a^2\ll\log|P|$.

For $x\in P$ choose a lift $Y$ and put

$$
 p(x)=\min_{\lambda}\operatorname{rank}(Y-\lambda I),
 \qquad \delta=2^{-32},
$$

where the minimum is over the algebraic closure. We call $x$ large in support if $p(x)>\delta a$. The minimum is independent of the lift and invariant under conjugation and inversion. It is zero exactly at $1$, and $p(xy)\le p(x)+p(y)$ by subtracting the product of the two minimizing scalars. If $p(x)<a/2$, the eigenspace of dimension greater than $a/2$ is unique. Frobenius fixes its eigenvalue, so the lift may be rescaled over the scalar field to give $\operatorname{rank}(Y-I)=p(x)$. The rescaled matrix need only represent the same projective map.

---

<a id="1_foundations/3_classical::lem::centralizer"></a>`lem::centralizer` << [def::support](#1_foundations/3_classical::def::support)

**Lemma (A fixed drop in logarithmic order).**
For large enough $a$, any $x$ large in support satisfies

$$
 \log|C_P(x)|\le (1-\delta/4)\log|P|.
$$

**Proof.**
By [LarsenTiep](../references.md#references::ref::LarsenTiep), the class of a lift has at least $|\widetilde P|^{\delta/3}$ elements. Each fiber over the projective class has size at most $a$, since scalar matrices in the cover have determinant one. As $\log a=o(\log|P|)$, the projective class has size at least $|P|^{\delta/4}$. Apply orbit–stabilizer. $\blacksquare$

---

<a id="1_foundations/3_classical::lem::degree"></a>`lem::degree` << [1_foundations/1_notation::def::scale](1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Small complex representations).**
Let $T$ be a nonabelian finite simple group other than an alternating group. If $T$ admits a nontrivial complex representation of degree $n$, then $\log |T|\ll \log^2(2n)$. In particular there is an absolute $C_*>1$ such that

$$
                n\le X^{10}\ \Longrightarrow\ \log |T|\le C_* (\log X)^2 .
$$

**Proof.**
By [Wilson](../references.md#references::ref::Wilson) it suffices to consider groups of Lie type and a finite list. In Lie rank $r$ and field parameter $q$ the order formulas give $\log|T|\ll r^2\log q$. The minimum degree bound in [NikolovPyber](../references.md#references::ref::NikolovPyber) gives $r\log q\ll \log(2n)$. This proves the estimate since $q\ge2$. Absorb the finite list in the constant. $\blacksquare$

---

<a id="1_foundations/3_classical::lem::simultaneous"></a>`lem::simultaneous` << [def::support](#1_foundations/3_classical::def::support), [1_foundations/1_notation::def::diameter](1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (One short conjugator).**
Let $P$ be classical of sufficiently large natural dimension $a$, with any generating set. For any list $x_1,\ldots,x_k$ of nonidentity elements of $P$ and any $z\ne1$ there is a word $g$ of length at most $a^{4k}$ such that

$$
                 [x_i,gzg^{-1}]\ne1
           \quad\text{for at least } k/3\text{ indices }i .
$$

**Proof.**
For each $i$ enclose $C_P(x_i)$ in a maximal subgroup. The action on its cosets is faithful and primitive, with nonalternating simple socle $P$. For a uniform $g$, the probability of $gzg^{-1}$ belonging to that subgroup is the fixed point ratio of $z$, at most $4/7$ by [Burness](../references.md#references::ref::Burness). Thus some conjugator succeeds on a set $I$ of at least $k/3$ indices.

Choose lifts $Y_i,Z$ of $x_i,z$. At a conjugate $Z'$ of $Z$, success means the matrices $Y_i Z'$ and $Z'Y_i$ are not proportional. For each $i\in I$ fix a two-row minor of these vectorized columns which is nonzero at the chosen conjugate. Their product is a linear functional of $(Z')^{\otimes 2|I|}$. Conjugation on endomorphisms factors through $P$. Starting at $Z^{\otimes 2|I|}$, the spans of the orbit under words of length at most $j$ stabilize within $a^{4|I|}$ steps, the ambient dimension. Equality at consecutive steps implies invariance under all letters. The functional therefore survives on some word in that range. $\blacksquare$
