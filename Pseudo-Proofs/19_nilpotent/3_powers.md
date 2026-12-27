---
namespace: 19_nilpotent/3_powers
imports:
  - 1_filtrations.md
  - 2_logarithms.md
---

# Adjoint powers in the associated graded action

We work over $\mathbb F_p$. The endomorphisms in this argument act on a Lie algebra and a module simultaneously. This allows a long sequence of equal adjoints to be replaced on both spaces using a single Lie element.

---

<a id="19_nilpotent/3_powers::def::graded_pair"></a>`def::graded_pair` << [19_nilpotent/1_filtrations::def::graded_brackets](1_filtrations.md#19_nilpotent/1_filtrations::def::graded_brackets)

**Definition (A graded Lie algebra and module).**
Let $\mathfrak l$ be a finite dimensional positively graded Lie algebra and $M$ a finite dimensional positively graded module for $\mathfrak l$. Thus the action of a homogeneous element of degree $i$ takes $M_j$ to $M_{j+i}$, and the action of a bracket is the commutator of the actions. Write $A_u$ for the endomorphism of $\mathfrak l\oplus M$ given by $\operatorname{ad}u$ on $\mathfrak l$ and the given action on $M$.

We consider pairs equipped with spanning sets $(x_s)$ of $\mathfrak l_1$ and $(y_\lambda)$ of $M_1$, satisfying for $i\ge1$

$$
 \mathfrak l_{i+1}=[\mathfrak l_1,\mathfrak l_i],
       \qquad M_{i+1}=\mathfrak l_1 M_i .
$$

Each right side denotes a linear span. The zero module with empty spanning set is allowed.

---

<a id="19_nilpotent/3_powers::lem::mixed_powers"></a>`lem::mixed_powers`

**Lemma (Mixed terms of a power).**
In an associative algebra over $\mathbb F_p$, the element

$$
                (U_1+\cdots+U_r)^p-\sum_{i=1}^r U_i^p
$$

is a sum of scalar multiples of Lie brackets with $p$ leaves in the $U_i$, each involving at least two of the indicated variables. Each multihomogeneous component admits such an expression with the corresponding multiplicities.

**Proof.**
For two variables, formal differentiation in a central indeterminate $t$ gives

$$
 \frac{d}{dt}(U+tV)^p
   =\sum_{j=0}^{p-1}(U+tV)^jV(U+tV)^{p-1-j}
   =(\operatorname{ad}(U+tV))^{p-1}V .
$$

The last identity follows by expanding with left and right multiplications and using $(-1)^j\binom{p-1}{j}=1$ in $\mathbb F_p$. The coefficient of $t^k$ in the original power for $1\le k<p$ is recovered by dividing the coefficient of $t^{k-1}$ in the derivative by $k$. Every contributing bracket has exactly $k$ occurrences of $V$. For more variables add one summand at a time and expand the brackets by linearity. This is a formal identity before the variables are evaluated in any algebra. $\blacksquare$

---

<a id="19_nilpotent/3_powers::lem::inner_power"></a>`lem::inner_power` << [def::graded_pair](#19_nilpotent/3_powers::def::graded_pair)

**Lemma (A power represented by a higher weight).**
Suppose that $A_{x_s}^b=0$ for every specified generator and some integer $b\ge1$ with $2b-2<p$. Then for every $u\in\mathfrak l_i$ there exists $w\in\mathfrak l_{pi}$ such that

$$
                         A_u^p=A_w.
$$

**Proof.**
The assertion is preserved by linear combinations in a fixed degree. Indeed $[A_u,A_v]=A_{[u,v]}$, so [mixed_powers](#19_nilpotent/3_powers::lem::mixed_powers) represents all mixed terms by elements of degree $pi$. Pure terms scale by $p$-th powers of scalars. Since $b\le p$, the assertion holds in degree one with $w=0$ on each generator.

Use induction on degree. Take $x=x_s$ and suppose $A_u^p=A_w$ in degree $i$. In the polynomial ring over the endomorphism algebra put

$$
 C(t)=\sum_{j=0}^{b-1}\frac{t^j A_x^j}{j!},\qquad
 U(t)=C(t)A_u C(-t).
$$

The polynomials $C(t)$ and $C(-t)$ are inverses by the one-variable exponential identity through degree $b-1$ and $A_x^b=0$. Left and right multiplication commute, so

$$
  U(t)=\sum_{j=0}^{2b-2}t^j U_j,\qquad
  U_j=\frac{(\operatorname{ad}A_x)^j A_u}{j!}
         = A_{(\operatorname{ad}x)^j u / j!}.
$$

All factorials are units. If $b=1$ then $A_{[x,u]}=0$ and there is nothing to prove. Otherwise $U_1=A_{[x,u]}$. Conjugation gives

$$
                 U(t)^p=C(t)A_wC(-t)
$$

of degree at most $2b-2<p$. In the coefficient of $t^p$ on the left, the only pure term is $U_1^p$. Every mixed term in the expression from [mixed_powers](#19_nilpotent/3_powers::lem::mixed_powers) is a bracket with $p$ leaves $U_j$ whose indices sum to $p$. Each $U_j$ is represented by an element of degree $i+j$. Thus the sum of the mixed terms is $A_z$ for some $z\in\mathfrak l_{pi+p}$. The coefficient is zero, so $A_{[x,u]}^p=A_{-z}$.

Such brackets span $\mathfrak l_{i+1}$ by the generation hypothesis. This proves the induction. The coefficient comparison was in a polynomial ring and requires no extension of the finite field. $\blacksquare$

---

<a id="19_nilpotent/3_powers::def::log_pair"></a>`def::log_pair` << [19_nilpotent/2_logarithms::as::short_unipotence](2_logarithms.md#19_nilpotent/2_logarithms::as::short_unipotence), [19_nilpotent/2_logarithms::def::logarithms](2_logarithms.md#19_nilpotent/2_logarithms::def::logarithms), [def::graded_pair](#19_nilpotent/3_powers::def::graded_pair)

**Definition (Grading of the logarithms and ideal).**
With the logarithms and ideals above set

$$
 \mathfrak l_i=L_i/(L_{i+1}+pL_i),\qquad
 M_i=I_{i-1}/(I_i+pI_{i-1})\qquad(i\ge1).
$$

Use the direct sums of the respective layers, with bracket and action induced by the bracket in $L$. Take the specified spanning vectors of degree one to be the images of the $X_s$ and $\Delta_z X_s$, respectively, for $s\in S$ and $z\in\mathcal Z$.

---

<a id="19_nilpotent/3_powers::prop::log_pair_properties"></a>`prop::log_pair_properties` << [19_nilpotent/2_logarithms::as::short_unipotence](2_logarithms.md#19_nilpotent/2_logarithms::as::short_unipotence), [19_nilpotent/2_logarithms::def::logarithms](2_logarithms.md#19_nilpotent/2_logarithms::def::logarithms), [19_nilpotent/2_logarithms::def::relative_leaf](2_logarithms.md#19_nilpotent/2_logarithms::def::relative_leaf), [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series), [def::graded_pair](#19_nilpotent/3_powers::def::graded_pair), [def::log_pair](#19_nilpotent/3_powers::def::log_pair)

**Proposition (The pair associated to the logarithms).**
This is a graded pair in the sense of [graded_pair](#19_nilpotent/3_powers::def::graded_pair). It satisfies the conclusion of [inner_power](#19_nilpotent/3_powers::lem::inner_power), and each of the two spaces has dimension at most $(\log_p|V|)^2$. If $c=c(P,Z)\ge2$, then $M_c\ne0$. A nonzero bracket in $M_c$ with one of the specified module inputs, ordinary generator inputs elsewhere and a final ordinary leaf yields a nonidentity group tree under [relative_leaf](2_logarithms.md#19_nilpotent/2_logarithms::def::relative_leaf).

**Proof.**
The inclusions of [log_action](2_logarithms.md#19_nilpotent/2_logarithms::lem::log_action) make the operations well-defined. Changing a representative by the next term increases the target index by one and changing it by a multiple of $p$ adds a multiple of $p$ in the target. The action identity follows from Jacobi. Generation in degree one follows from generation of $L$ by the $X_s$ and the last assertion of [relative_action](2_logarithms.md#19_nilpotent/2_logarithms::lem::relative_action). The recursive span identities follow from the definitions of $L_{i+1}, I_i$.

For each generator the operator $A_{x_s}^{2a-1}$ is zero by the logarithm calculation on the underlying endomorphism ring. Indeed each iteration on either associated graded space is induced by the corresponding iteration of $\operatorname{ad}X_s$ before passing to the quotients. Taking $b=2a-1$ gives $2b-2<p$ by the unipotence hypothesis.

The sum of the dimensions of the $\mathfrak l_i$ is at most $\log_p|L|$ by multiplying the successive indices before reduction modulo $p$. Likewise $\dim M\le\log_p|I_0|$. Both are at most $\log_p|\operatorname{End}(V)|$. A generating set of $V$ of size at most $\log_p|V|$ is obtained by adjoining elements outside the current subgroup, so the bound on the endomorphism ring follows by specifying the images of those generators.

Now [relative_class](2_logarithms.md#19_nilpotent/2_logarithms::prop::relative_class) gives $I_c=0$ and $I_{c-1}\ne0$. The latter is a finite abelian $p$-group, so $I_{c-1}/pI_{c-1}\ne0$ and this quotient is $M_c$. Evaluating the indicated tree with the original logarithms gives a value representing its graded value. Hence the Lie value in $I_{c-1}$ is nonzero and the same proposition detects the group word. $\blacksquare$
