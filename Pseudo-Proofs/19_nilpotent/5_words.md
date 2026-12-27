---
namespace: 19_nilpotent/5_words
imports:
  - 1_filtrations.md
  - 4_trees.md
  - ../17_shifts/4_cyclotomic.md
---

# Short representatives of bracket trees

The tree in this argument may have been chosen on a small quotient. We construct words valid throughout a given group for every allowed substitution at the leaves. At the last weight only the ordinary bracket laws in the group and its lower central quotients are needed.

---

<a id="19_nilpotent/5_words::def::assignments"></a>`def::assignments` << [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series), [19_nilpotent/1_filtrations::def::graded_brackets](1_filtrations.md#19_nilpotent/1_filtrations::def::graded_brackets), [19_nilpotent/4_trees::def::ordered_tree](4_trees.md#19_nilpotent/4_trees::def::ordered_tree), [19_nilpotent/4_trees::def::cut](4_trees.md#19_nilpotent/4_trees::def::cut)

**Definition (Substitution in a tree).**
Retain the shape and repeated positions of an ordered tree. For a group $B$ assign a letter with value in $B$ to each ordinary leaf, subject to the sharing rule. When there is one module leaf, choose $N\triangleleft B$ and assign that leaf a letter with value in $N_1=[B,N]$. We call it the relative leaf.

The original tree $T$ evaluates by group commutators. If its weight is $s$, set $D_i=\gamma_i(B)$ for an ordinary tree and $D_i=N_i$ for a tree containing the relative leaf. By [commutator_weights](1_filtrations.md#19_nilpotent/1_filtrations::lem::commutator_weights) the value belongs to $D_s$. Denote its class in $D_s/D_{s+1}$ by $\langle T\rangle$. The class is precisely the corresponding graded bracket by [graded_ring](1_filtrations.md#19_nilpotent/1_filtrations::lem::graded_ring). At each subtree use the series belonging to its own kind.

An implementing word is written in the leaf letters and their inverses. Its length counts occurrences after all repetitions have been expanded. Separate letters may have the same initial value and may subsequently vary independently, subject to the sharing rule.

---

<a id="19_nilpotent/5_words::lem::polynomial_action"></a>`lem::polynomial_action` << [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series), [19_nilpotent/1_filtrations::def::graded_brackets](1_filtrations.md#19_nilpotent/1_filtrations::def::graded_brackets), [19_nilpotent/4_trees::def::ordered_tree](4_trees.md#19_nilpotent/4_trees::def::ordered_tree), [def::assignments](#19_nilpotent/5_words::def::assignments)

**Lemma (An ordered polynomial in conjugations).**
At a product step of an ordered tree of weight $s$, let the ordinary input trees $U_i$ have weights $h_i$, with positive multiplicities $n_i$. Let the inner tree $Z$ have weight $d>s/2$. Suppose

$$
   u_i\in\gamma_{h_i}(B),\qquad z\in D_d,\qquad
   u_i\bmod\gamma_{h_i+1}(B)=c_i\langle U_i\rangle,
      \qquad z\bmod D_{d+1}=c_0\langle Z\rangle
$$

in the additive quotients, for integers $c_i,c_0$. For each $i$ suppose $F_i\in\mathbb Z[T]$ satisfies

$$
 F_i(T)\equiv b_i(T-1)^{n_i}\pmod{(T-1)^{n_i+1}} .
$$

On $D_d/D_{s+1}$ write $P_i$ for conjugation by $u_i$. Then

$$
           F_1(P_1)\cdots F_l(P_l)\,(z\bmod D_{s+1})
           =
           c_0\prod_{i=1}^l (b_i c_i^{n_i})\,
                        \langle T_{\rm tree}\rangle
$$

inside this abelian group, with $T_{\rm tree}$ the full tree at this step and the right side viewed in its subgroup $D_s/D_{s+1}$.

**Proof.**
In the ordinary case $[D_d,D_d]\le D_{2d}$. In the relative case $N_d\le\gamma_{d+1}(B)$ gives $[D_d,D_d]\le D_{2d+1}$ by [commutator_weights](1_filtrations.md#19_nilpotent/1_filtrations::lem::commutator_weights). Thus $D_d/D_{s+1}$ is abelian. The endomorphism $P_i-1$ raises the index of the series by at least $h_i$, because on any representative $w\in D_j$ it gives the class of $[u_i,w]$. The induced maps from index $j$ to $j+h_i$ are the graded actions by $c_i\langle U_i\rangle$.

Expand each $F_i$ in powers of $T-1$, keeping the order of the factors. Terms above the indicated powers vanish since

$$
                         d+\sum_i n_i h_i=s.
$$

Only the product of the indicated terms contributes. Its value is the asserted multiple by biadditivity in each input of the graded bracket. $\blacksquare$

---

<a id="19_nilpotent/5_words::prop::short_representatives"></a>`prop::short_representatives` << [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series), [19_nilpotent/4_trees::def::ordered_tree](4_trees.md#19_nilpotent/4_trees::def::ordered_tree), [19_nilpotent/4_trees::def::cut](4_trees.md#19_nilpotent/4_trees::def::cut), [def::assignments](#19_nilpotent/5_words::def::assignments)

**Proposition (Words at the root and the cut).**
Let $R\ge2$ and $C\ge1$. Take an ordered tree $T$ of weight $c\le R$ with a cut $T_r$ at weight $r$, recursive height at most $C\log(2c)$ and $\prod_i(1+n_i)\le R^C$ at every product step. Use one of the following two hypotheses.

- There is a prime $p$ with $n_i<p$ at every product step.
- The exponent of $B$ divides some positive integer $M\le R$.

There are implementing words $W,W_r$ for the root and the cut, each of length at most

$$
                     \exp\big(O_C(\log(2R)\log(2c))\big).
$$

The word $W_r$ uses only leaves in the cut. For every substitution, $W\in D_c$ and $W_r\in D_r$, with

$$
       W\bmod D_{c+1}=a_c\langle T\rangle,\qquad
       W_r\bmod D_{r+1}=a_r\langle T_r\rangle
$$

for fixed positive integers $a_r\mid a_c$ independent of the substitution. In the first case the integers are prime to $p$, and in the second case both may be taken equal to one. If the outside assignments are fixed and $D_{c+1}=1$, then the group value of $W$ is determined by the class of $W_r$ in $D_r/D_{r+1}$.

**Proof.**

1. **Lifting through the cut.** Construct representatives at every step. At a leaf use the assigned letter, and at an ordinary bracket of two inputs use the commutator of their words. By [graded_ring](1_filtrations.md#19_nilpotent/1_filtrations::lem::graded_ring) the latter multiplies the two input scalars. This includes the separate outer bracket.

   At a product step use the previous representatives as $u_i,z$ in [polynomial_action](#19_nilpotent/5_words::lem::polynomial_action). For the first hypothesis apply [factorial_difference](../17_shifts/4_cyclotomic.md#17_shifts/4_cyclotomic::lem::factorial_difference) with $n=n_i$ to choose $F_i$ of degree and coefficient absolute sum at most $(2n_i)^{C_*}$, for an absolute $C_*\ge1$, with $b_i=n_i!$. For the second take $F_i(T)=(T-1)^{n_i}$ and $b_i=1$. The new scalar is the product given by the lemma. In particular every factorial used in the first case is prime to $p$.

2. **Coefficient bounds.** Expand the ordered product in powers of the $P_i$. For a term with indices $j_1,\ldots,j_l$ and coefficient $a$, use the word

   $$
                      \big(z^{\,u_1^{j_1}\cdots u_l^{j_l}}\big)^a .
   $$

   Here the inner superscripts $j_i$ and the outer superscript $a$ mean integer powers, and the intervening superscript means conjugation. The order gives precisely $P_1^{j_1}\cdots P_l^{j_l}$ with the convention $x^g=gxg^{-1}$. In the second case reduce $a$ modulo $M$ to $0,\ldots,M-1$. This reduction is valid on the quotient for every input. Concatenate the words in any fixed order. They lie in $D_d$, and their product represents the prescribed class in $D_s/D_{s+1}$ by the lemma. Thus the product itself belongs to $D_s$.

   In the first case the sum of absolute coefficients is at most

   $$
                 \prod_i (2n_i)^{C_*}
                  \le\Big(\prod_i(1+n_i)\Big)^{2C_*}
                  \le R^{2CC_*}.
   $$

   In the second case there are at most $\prod_i(1+n_i)\le R^C$ terms and each reduced coefficient is at most $R$. In either case $\sum_i j_i\le c(2c)^{C_*}$. If the longest input word has length $L$, the new word has length at most $R^{O_C(1)} L$. Iterating over the recursive height proves the length bound, including for the implementing word constructed at the cut.

3. **Passage to the root.** Each step from the cut toward the root uses the output of the preceding subtree once in the original bracket tree. With all other leaves fixed, the outer graded brackets therefore give an additive map $F:D_r/D_{r+1}\to D_c/D_{c+1}$. Also at each such step the formula for the new scalar contains the inner scalar once, so $a_r\mid a_c$. For the actual words this gives

   $$
             W\bmod D_{c+1}=
                       (a_c/a_r) F(W_r\bmod D_{r+1}).
   $$

   The ratio is an integer computed before evaluating the words. This proves the last assertion even if other prime factors of the group divide $a_r$. $\blacksquare$
