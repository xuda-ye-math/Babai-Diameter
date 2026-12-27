---
namespace: 21_closures/5_columns
imports:
  - ../4_sections/1_setup.md
  - ../4_sections/2_blocks.md
  - 2_normal_words.md
  - 4_witness.md
---

# Column actions for the short witnesses

We retain the short tests and their blocks<sup>[seed_data](4_witness.md#21_closures/4_witness::as::seed_data), [witness_blocks](4_witness.md#21_closures/4_witness::def::witness_blocks)</sup>. In particular $D$ is generated normally by $\mathcal D$, and $C$ contains every element of $Z(D)$ of length at most $M_C$. The argument uses only short elements of the center when forming phase columns.

---

<a id="21_closures/5_columns::def::tests"></a>`def::tests` << [21_closures/4_witness::def::witness_blocks](4_witness.md#21_closures/4_witness::def::witness_blocks), [4_sections/2_blocks::def::phase](../4_sections/2_blocks.md#4_sections/2_blocks::def::phase)

**Definition (Short columns).**
Set

$$
   \mathcal W=\{y\in Y^M:\sigma(y)=1\},\qquad
   \mathcal A_0=\mathcal D^{Y^b},\qquad
   \mathcal A_i=\mathcal A_0^{\mathcal W^i}
                           \quad(0\le i\le b_1).
$$

These symmetric test sets inside $D$ increase by inclusion. Their elements have length at most $M_D+2b+2b_1M<M_C/10$, and centralize $C$ since $C\le Z(D)$. Thus they fix each block. Their pairwise commutators belong to $D'\cap Y^{M_C}\le C$. For a block $E$ of dimension $n_E$ let

$$
    v_i(x)=(\chi_E(x,t))_{t\in\mathcal A_i},\qquad
    F_i=\langle v_i(x):x\in\mathcal A_i\rangle .
$$

Here $\chi_E$ denotes the phase<sup>[phase](../4_sections/2_blocks.md#4_sections/2_blocks::def::phase)</sup> for the blocks of $C$, and multiplication in $F_i$ is coordinatewise. The same formula defines $v_i(x)$ for other $x$ whenever all pairs satisfy the phase conditions.

---

<a id="21_closures/5_columns::lem::column_restriction"></a>`lem::column_restriction` << [def::tests](#21_closures/5_columns::def::tests)

**Lemma (Column actions at individual stopping indices).**
For each $E$ there is an index $i<b_1$, a group $F_E=F_i$ of order at most $2n_E^2$ and a map

$$
       \theta_E:\mathcal W\longrightarrow\operatorname{Aut}(F_E)
$$

preserving products whenever both inputs and the product lie in $\mathcal W$. For $x\in\mathcal A_i$ and $y\in\mathcal W$ one has $\theta_E(y)v_i(x)=v_i(x^y)$. In particular $\log|\operatorname{Aut}(F_E)|=O(K^2)$.

**Proof.**

1. **Number of columns.** For each $i$, every product of at most $2n_E^2$ generating columns is the column of the corresponding product $w$ of test elements. In fact every prefix belongs to $D$ and has length at most $2X^6 M_C\le X^7$. Its commutator with $t\in\mathcal A_i$ is a product of the individual commutators because $D'\le Z(D)$. Thus the commutator belongs to $C$, even for a prefix of length larger than $M_C$. The prefix centralizes $C$, so fixes the blocks. This verifies all the input conditions of [phase_rules](../4_sections/2_blocks.md#4_sections/2_blocks::lem::phase_rules) for the successive multiplications, including inverses by symmetry of the table.

   If $|F_i|>2n_E^2$, this ball of column products already has at least $2n_E^2+1$ values since a generating ball grows strictly until it fills the group. This contradicts [column_bound](../4_sections/2_blocks.md#4_sections/2_blocks::lem::column_bound) with tests $\mathcal A_i$.

2. **A stopping index.** Restricting the coordinates of $F_{i+1}$ to $\mathcal A_i$ gives an image containing $F_i$ since each old generator remains available. Thus $|F_i|$ divides $|F_{i+1}|$. As $\log_2(2n_E^2)< b_1$, there is a step of equality. At this step the restriction identifies $F_{i+1}$ with $F_i$. We choose this index separately for each block.

3. **Changing the tests.** For $y\in\mathcal W$ extend a column in $F_i$ uniquely to $F_{i+1}$ and read the entries at $y^{-1}ty$ for $t\in\mathcal A_i$. This is multiplicative on columns. On a generator $v_i(x)$ the extension is $v_{i+1}(x)$, so by simultaneous conjugation in [phase_rules](../4_sections/2_blocks.md#4_sections/2_blocks::lem::phase_rules) the resulting column is $v_i(x^y)$. This belongs to $F_i$ since $x^y\in\mathcal A_{i+1}$.

   For $y,z,yz\in\mathcal W$, the first result $v_i(x^z)$ extends uniquely to $v_{i+1}(x^z)$. Reading at $y^{-1}ty$ gives $v_i(x^{yz})$ by the same rule, as $x^{yz}\in\mathcal A_{i+1}$. This proves local multiplication on generators and hence on $F_i$. The identity and inverse rules give automorphisms. At most $\log_2 |F_i|$ generators suffice by order doubling, so the log order of the automorphism group is at most $\log_2 |F_i|\log|F_i|=O(K^2)$. $\blacksquare$

---

<a id="21_closures/5_columns::lem::column_kernel"></a>`lem::column_kernel` << [def::tests](#21_closures/5_columns::def::tests)

**Lemma (Central commutators).**
For $y\in\mathcal W$ with $\theta_E(y)=1$ for every block in [column_restriction](#21_closures/5_columns::lem::column_restriction), one has

$$
                       [y,c]\in C\qquad(c\in\mathcal A_0).
$$

**Proof.**
Take $c,t\in\mathcal A_0$. For each $E$ both are in the selected $\mathcal A_i$. The action formula and [phase_rules](../4_sections/2_blocks.md#4_sections/2_blocks::lem::phase_rules) give

$$
      \chi_E([y,c],t)=\chi_E(c^y,t)\chi_E(c,t)^{-1}=1.
$$

All relevant commutators with $t$ lie in $D'\cap Y^{M_C}\le C$, since $c^y\in\mathcal A_{i+1}$ and the lengths of test elements are below $M_C/10$. The phase criterion shows that $[y,c]$ commutes with $\mathcal A_0$. By [seed_propagation](4_witness.md#21_closures/4_witness::lem::seed_propagation) it centralizes $D$. It lies in $D$ by normality, and has length at most $M_C$, so it belongs to $C$. $\blacksquare$

---

<a id="21_closures/5_columns::lem::transfer"></a>`lem::transfer` << [21_closures/4_witness::as::seed_data](4_witness.md#21_closures/4_witness::as::seed_data), [21_closures/4_witness::def::witness_blocks](4_witness.md#21_closures/4_witness::def::witness_blocks), [def::tests](#21_closures/5_columns::def::tests)

**Lemma (Return from short witness permutations).**
Let $S=\sigma(Y)$ and $A\subseteq U\cap Y$. For $0\le j\le h_0$ integral, suppose

$$
                      \operatorname{dl}\langle\sigma(A)^{S^{Jb}}\rangle\le j .
$$

Then $\operatorname{dl}\langle A^H\rangle\le j+O(\log(2K))$.

**Proof.**

1. **Reaching the block kernel.** Use the short words<sup>[normal_data](2_normal_words.md#21_closures/2_normal_words::as::normal_data)</sup> with ambient group and normal subgroup both $H$, generating set $Y$, and $J,b$ as in the short tests. Write $A_i$ for the resulting commutator tables starting at $A$. These tables are contained in $U$. Their word lengths satisfy $l_0=1$ and $l_{i+1}\le4l_i+4b$, so

   $$
        l_j\le4^j+\frac{4b}{3}(4^j-1)\le4^j(1+2b).
   $$

   Push the conjugations in the expression for an element of $A_j$ down to the original letters. Every conjugator has length at most $jb$, and the full expanded word has length at most $4^j(1+2jb)=R^{O(1)}$. Local multiplication along this word shows that its permutation lies in $\langle\sigma(A)^{S^{Jb}}\rangle^{(j)}$. In particular $\sigma(A_j)$ is trivial.

   Take $\mathcal B$ to consist of $A_j^{Y^{Jb}}$, its inverses and $1$. Each member has length at most $T_0$ since $4^J(1+2b)+2Jb\le T_0$. Every member fixes all blocks by local multiplication, so $\mathcal B^{\lfloor M/T_0\rfloor}\subseteq\mathcal W$.

2. **A uniform bound in the columns.** For each block consider $G_E=\langle\theta_E(\mathcal B)\rangle$. It has log order at most $C' K^2$ for an absolute $C'$ by [column_restriction](#21_closures/5_columns::lem::column_restriction). By [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) the $h_0$-th derived group has generators represented by expressions of length $O(K^2 4^{h_0})\le M/T_0$ in these images. Substituting corresponding letters from $\mathcal B$ makes each expression trivial since it is built from successive commutators and conjugates in $U$ and $U^{(h_0)}=1$. All prefixes belong to $\mathcal W$, so local multiplication of $\theta_E$ makes the original generators trivial as well.

   Thus $G_E$ is soluble. Use the soluble bound of [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) at log order bound $C'K^2$ and also the bound $h_0$. All $G_E$ have derived length at most an integer $j_1=O(\log(2K))$ with $j_1\le h_0$.

3. **Pushing conjugations to the leaves.** Put $j'=j+j_1+2\le J$ for large $X$ by $\log K=o(W')$. In an expression for any member of $A_{j'}$, push each conjugation above the $A_j$ level down to that level. The resulting tree has height $j_1+2$ and leaves in $\mathcal B$ since each path costs at most $Jb$ conjugating letters. All subwords have $\mathcal B$ length at most $4^{j_1+2}\le M/T_0$, so they lie in $\mathcal W$. At height $j_1$ from the leaves all values $x$ have $\theta_E(x)=1$ for every block, by the derived length bound and local multiplication.

   For fixed $c\in\mathcal A_0$ these values satisfy $[x,c]\in C$ by [column_kernel](#21_closures/5_columns::lem::column_kernel), and they centralize $C$ by [witness](4_witness.md#21_closures/4_witness::lem::witness). The commutator identity $[uv,c]=u[v,c]u^{-1}[u,c]$ now gives a homomorphism $x\mapsto[x,c]$ from the group they generate into $C$. At height $j_1+1$ the values therefore commute with $\mathcal A_0$, hence with $D$ by [seed_propagation](4_witness.md#21_closures/4_witness::lem::seed_propagation). They also lie in $U\cap Y^M$, so the two children of the root commute by [short_layers](4_witness.md#21_closures/4_witness::lem::short_layers).

   This proves $A_{j'}\subseteq\{1\}$. The whole $Y$ ball required in [normal_words](2_normal_words.md#21_closures/2_normal_words::thm::normal_words) is in the model, and $J=o(\sqrt K)$. That theorem gives $\langle A^H\rangle^{(j')}=1$ and finishes the proof. $\blacksquare$
