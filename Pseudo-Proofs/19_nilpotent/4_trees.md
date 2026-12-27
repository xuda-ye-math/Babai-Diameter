---
namespace: 19_nilpotent/4_trees
imports:
  - 3_powers.md
  - 1_filtrations.md
  - 2_logarithms.md
---

# Bracket trees with a specified large subtree

We choose a nonzero bracket and a large subtree whose inputs can later vary independently of the remaining leaves. The tree is built from ordered products of adjoint operators. The number of choices of partial multiplicities will be controlled by a local vector space dimension.

---

<a id="19_nilpotent/4_trees::def::ordered_tree"></a>`def::ordered_tree` << [19_nilpotent/3_powers::def::graded_pair](3_powers.md#19_nilpotent/3_powers::def::graded_pair)

**Definition (Ordered tree).**
An ordinary tree has leaves in the specified spanning set of $\mathfrak l_1$. A module tree has one input from the specified spanning set of $M_1$, with all other leaves ordinary. Its value lies in $M$, and the bracket of an ordinary left value with a module right value uses the action. The weight of a tree is its number of leaves, and its value is homogeneous of this degree.

Use single leaves and, for weight two, brackets with ordinary left leaf. For weight $s\ge3$ permit expressions

$$
          A_{U_1}^{n_1}\cdots A_{U_l}^{n_l} Z,\qquad
          d=\deg Z,\qquad
          s=d+\sum_{i=1}^l n_i\deg U_i,\qquad
          s/2<d<s.
$$

Here the $U_i$ are ordinary trees, and the inner tree $Z$ is of the same kind as the output. The powers denote repeated bracketing on the left with the indicated tree. They use positive integers $n_i$. The indicated order is part of the expression.

Regard the $n_i$ copies of $U_i$ in that position as sharing their leaf assignments. Separate positions and the inner tree have independent assignments even if the initial trees are identical. Apply this rule recursively. A separate outer bracket of an ordinary leaf on the left with an ordered tree on the right is also allowed, with independent assignments.

---

<a id="19_nilpotent/4_trees::lem::ordered_basis"></a>`lem::ordered_basis` << [19_nilpotent/3_powers::def::graded_pair](3_powers.md#19_nilpotent/3_powers::def::graded_pair), [def::ordered_tree](#19_nilpotent/4_trees::def::ordered_tree)

**Lemma (Basis with few partial multiplicities).**
Let $\mathfrak l,M$ be a graded pair, and let $D\ge2$ bound both dimensions. Prescribe $d_s$ with $s/2<d_s<s$ for every $s\ge3$. Each homogeneous component of either space has a basis given by ordered trees using $d=d_s$ at each construction of weight $s$, with

$$
                         \prod_{i=1}^l(1+n_i)\le D
$$

at every such construction. If for each homogeneous $u\in\mathfrak l_j$ one has $A_u^p=A_w$ for some $w\in\mathfrak l_{pj}$, all the chosen multiplicities can also be taken strictly less than $p$.

**Proof.**
Use induction on the weight, treating both spaces together. For weights one and two choose a basis from the indicated spanning sets or their brackets. At a weight $s\ge3$ let $E$ stand for $\mathfrak l$ or $M$. Suppose $E_s\ne0$ and take a nonzero functional $\varphi$ on it. Set $d=d_s$. Use an ordered list of the ordinary basis elements already selected in degrees below $s$.

Consider products of actions by these ordinary basis elements on a chosen basis element $Z$ of $E_d$, of total weight $s$, varying also $Z$. Some product is detected by $\varphi$, since even the products with actions only in degree one span by the recursion in [graded_pair](3_powers.md#19_nilpotent/3_powers::def::graded_pair). Choose a detected product with the fewest individual actions.

Interchanging adjacent actions changes the value by a product with their commutator inserted instead of both. This commutator is the action of a single bracket of degree at most $s-d<s$. Expanding in the earlier bases gives fewer actions, all killed by $\varphi$. Thus the factors may be sorted without changing the evaluation by $\varphi$.

Among the shortest detected products choose the lexicographically least vector of multiplicities in the fixed basis order. Write the used basis elements as $U_1,\ldots,U_l$ in order, with multiplicities $n_i$. If the power condition holds and $n_i\ge p$, then $p$ consecutive copies may be replaced by an action of degree $p\deg U_i\le s-d$. Again expanding in earlier bases contradicts minimality of the number of actions.

For all integer vectors $\beta$ with $0\le\beta_i\le n_i$ form

$$
                  v_\beta=A_{U_1}^{\beta_1}\cdots A_{U_l}^{\beta_l}Z .
$$

These vectors are linearly independent. In a nonzero relation, restrict to one homogeneous degree supporting a nonzero coefficient. Among the indices with nonzero coefficient choose one with maximal $\sum_i\beta_i$ and, among these, lexicographically greatest $\beta$. Apply on the left the actions with complementary multiplicities $n_i-\beta_i$, then apply $\varphi$. All summands now have weight $s$. Every other summand has fewer actions or has the same number with lexicographically smaller total multiplicities. Thus those summands are killed. The chosen one is detected by the sorting argument, a contradiction.

Their number is the indicated product, bounded by $\dim E\le D$. As every nonzero functional detects a tree of the required kind, these trees span $E_s$. Select a basis from them. The lower nodes already have the required properties by induction. $\blacksquare$

---

<a id="19_nilpotent/4_trees::def::cut"></a>`def::cut` << [def::ordered_tree](#19_nilpotent/4_trees::def::ordered_tree)

**Definition (Cut at weight $r$).**
A cut of an ordered tree with $c$ leaves is a specified subtree of weight $r$ reached from the root by following only inner trees or right children of separate outer brackets. We allow the root itself. Thus the cut subtree occurs once and its assignments are independent of all outside assignments.

Call the recursive height the largest number of construction steps along a path from the expression to a leaf, counting each displayed product of actions as one step. In particular, this height counts a repetition of any multiplicity within one product at the same step.

---

<a id="19_nilpotent/4_trees::lem::ordinary_cut"></a>`lem::ordinary_cut` << [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series), [19_nilpotent/1_filtrations::def::graded_brackets](1_filtrations.md#19_nilpotent/1_filtrations::def::graded_brackets), [19_nilpotent/3_powers::def::graded_pair](3_powers.md#19_nilpotent/3_powers::def::graded_pair), [def::ordered_tree](#19_nilpotent/4_trees::def::ordered_tree), [def::cut](#19_nilpotent/4_trees::def::cut)

**Lemma (Ordinary cut selected on a small $p$-group).**
Let $P$ be a finite $p$-group of class $c\ge3$ with generating set $S$. For any integer $c/2<r\le c$, there is an ordinary ordered tree, written with input labels in $S$, of weight $c$ with a cut at weight $r$. Its value as a group commutator tree is nonidentity in $\gamma_c(P)$. The recursive height is $O(\log(2c))$, and every product in the construction satisfies

$$
               \prod_i(1+n_i)\le\max(2,\log_p |P|).
$$

**Proof.**
Take the ordinary graded Lie ring for $P$ and reduce each component modulo $p$. By [graded_ring](1_filtrations.md#19_nilpotent/1_filtrations::lem::graded_ring) this gives a graded pair with zero module. The degree-one spanning set consists of the images of $S$. Its full Lie algebra has dimension at most $\log_p|P|$ by the product of successive indices. Its degree $c$ component is nonzero because $\gamma_c(P)$ is a nontrivial abelian $p$-group.

Apply [ordered_basis](#19_nilpotent/4_trees::lem::ordered_basis) with $d_s=\lfloor s/2\rfloor+1$, except that $d_c=r$ if $r<c$. A weight $c$ basis element gives a nonzero residue. The underlying group word represents this residue by the definition of the brackets. If $r=c$ use the whole expression as the cut, and otherwise use the inner tree of weight $r$. At an ordinary construction with the default $d_s$, every input tree has at most $3s/4$ leaves. Only the root can use the exceptional choice, giving the height bound. $\blacksquare$

---

<a id="19_nilpotent/4_trees::lem::relative_cut"></a>`lem::relative_cut` << [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series), [19_nilpotent/2_logarithms::as::short_unipotence](2_logarithms.md#19_nilpotent/2_logarithms::as::short_unipotence), [19_nilpotent/2_logarithms::def::relative_leaf](2_logarithms.md#19_nilpotent/2_logarithms::def::relative_leaf), [19_nilpotent/3_powers::def::log_pair](3_powers.md#19_nilpotent/3_powers::def::log_pair), [def::ordered_tree](#19_nilpotent/4_trees::def::ordered_tree), [def::cut](#19_nilpotent/4_trees::def::cut)

**Lemma (Relative cut selected by logarithms).**
Use the unipotence assumption with $c=c(P,Z)\ge4$. For every integer $c/2<r\le c$ there is a relative tree of weight $c$ with a cut at weight $r$ containing the relative leaf. It is an ordered module tree with one separate outer ordinary leaf, and its group value is nonidentity in $Z_c$. The recursive height is $O(\log(2c))$, and at every product in the construction

$$
        \prod_i(1+n_i)\le\max(2,(\log_p|V|)^2),\qquad n_i<p .
$$

**Proof.**
Use the associated graded pair of [log_pair_properties](3_powers.md#19_nilpotent/3_powers::prop::log_pair_properties), so the extra power condition in [ordered_basis](#19_nilpotent/4_trees::lem::ordered_basis) holds. For the bases through weight $c-1$, prescribe $d_s=\lfloor s/2\rfloor+1$ except that $d_{c-1}=r$ if $r<c-1$. The latter is allowed since $r>(c-1)/2$. The bounds on the product and the multiplicities now follow from the basis lemma.

As $M_c=\mathfrak l_1 M_{c-1}\ne0$, some specified generator acts nontrivially on a chosen basis element of $M_{c-1}$. Use this action as the final outer bracket. Its group value is nonidentity by [log_pair_properties](3_powers.md#19_nilpotent/3_powers::prop::log_pair_properties). The cut is the whole tree if $r=c$, its right child if $r=c-1$, and the inner tree of that right child otherwise. The unique module leaf belongs to the cut in all cases. The bound on the height follows from the decrease by a factor of at least $4/3$ at all but the two outermost steps of weight at least three. $\blacksquare$
