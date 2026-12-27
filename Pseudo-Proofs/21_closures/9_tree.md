---
namespace: 21_closures/9_tree
imports:
  - ../1_foundations/1_notation.md
  - ../20_rectangles/2_stability.md
  - 8_sandwich.md
---

# A commutator tree with few fixed shifts

Take $L=\langle\Sigma\rangle$ finite with $1\in\Sigma=\Sigma^{-1}$. We will use an increasing real function on rectangles. At each even step we add one derived group. At the next step we rewrite the current values as products of at most two conjugates, keeping the number of additional shifts under control. We use $x^g=gxg^{-1}$ throughout.

---

<a id="21_closures/9_tree::def::tree_data"></a>`def::tree_data` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable), [21_closures/8_sandwich::def::large_test](8_sandwich.md#21_closures/8_sandwich::def::large_test)

**Definition (Lengths and shifts).**
Take $X\ge\max(1,\log|L|)$ and integers $n\ge4$, $J\ge1$. Use $q,R_*,M_*,B_*$ from the test radius definition with $x=X$. Set

$$
   F=10^3(q+1)(M_*+1),\qquad L_j=F^j,\qquad
   r=F^{2J+4},\qquad d_0=1+(2q+1)J .
$$

Take a finite nonempty $B$ in $L$ with $D(B)=B^{-1}B\subseteq\Sigma$. Define

$$
          N=\langle D(B)^L\rangle,\qquad C=C_L(N),\qquad
          \bar L=L/C .
$$

A bar denotes the projection to this quotient. Fix an integer $q_0\ge1$ independent of the number $q$ of factors in a test. Rectangles $\mathbf V$ consist of $q_0$ nonempty subsets $V_i$ of $B$, ordered by coordinatewise inclusion. Write $D(\mathbf V)=\bigcup_i V_i^{-1}V_i$.

For a tuple $\mathbf g$ of at most $d_0$ shifts from $\Sigma^r$ including $1$ define

$$
 H_{\mathbf g}=\left\langle\bigcup_{g\in\mathbf g}D(B)^g\right\rangle,\qquad
 U_{\mathbf g}(\mathbf V)=
        \left\langle (D(\mathbf V)^g)^h:g\in\mathbf g,\ h\in H_{\mathbf g}\right\rangle .
$$

Extending a tuple can only enlarge either group. The second is normal in the first.

---

<a id="21_closures/9_tree::as::tree"></a>`as::tree` << [def::tree_data](#21_closures/9_tree::def::tree_data), [21_closures/8_sandwich::def::chain](8_sandwich.md#21_closures/8_sandwich::def::chain)

**Assumption (Chain bound and restriction).**
Assume $\overline{\Sigma^{B_*r}}$ has chain bound $n$. Let $\mathcal F$ be a real function on rectangles, increasing by inclusion and nonpositive when every coordinate is a singleton. For $\alpha>0$ set

$$
       \beta_j=(n+1)^{2J-j}d_0\alpha\qquad(0\le j\le2J).
$$

Require $\mathcal F(B,\ldots,B)>\beta_0$. For every indicated $\mathbf g$ and every rectangle $\mathbf V_0$, assume there is a subrectangle $\mathbf V$ with

$$
      \mathcal F(\mathbf V)\ge\mathcal F(\mathbf V_0)-d_0\alpha,\qquad
      U_{\mathbf g}(\mathbf V)^{(J)}=1 .
$$

---

<a id="21_closures/9_tree::lem::tree_tests"></a>`lem::tree_tests` << [as::tree](#21_closures/9_tree::as::tree)

**Lemma (Tests available at a node).**
Call an element $1\ne z\in N\cap\Sigma^r$ a solution if $Q_z=\langle z^L\rangle$ satisfies $Q_z'\le Z(Q_z)$. Suppose there is no solution. For any $w\in (N\cap\Sigma^l)\setminus C$ with $1\le l\le L_{2J}$ both of the following tests exist.

1. There are $b\in D(B)$ and $g\in\Sigma^n$ with $[b^g,w]\notin C$.
2. There is a product

   $$
        h=\prod_{\nu=1}^q (w^{\epsilon_\nu})^{a_\nu},
        \qquad \epsilon_\nu\in\{0,1,-1\},\qquad
        a_\nu\in(\Sigma\cup\{w,w^{-1}\})^{M_*},
   $$

   with $[w,w^h]\notin C$.

**Proof.**

1. **Conjugating a difference.** Use [extend](8_sandwich.md#21_closures/8_sandwich::lem::extend) in $\bar L$, taking its normal subgroup $\bar N$ and generating set $\Sigma'=\overline{\Sigma\cup\{w,w^{-1}\}}$. The ball of radius $B_*$ in these generators is contained in $\overline{\Sigma^{B_*l}}$. If the test did not exist, apply the extension with $\Omega=\bar\Sigma$, $a=\bar w$ and $b$ ranging over $\overline{D(B)}$. Both inputs have $\Sigma'$ length at most one. We get $[\bar w,\bar N]=1$, hence the normal closure of $\bar w$ is contained in $Z(\bar N)$. This gives $Q_w'\le Q_w\cap C\le Z(Q_w)$, a solution.

2. **Conjugating the current word.** Use [abelian_word](8_sandwich.md#21_closures/8_sandwich::prop::abelian_word) in the same quotient with the same $\Sigma'$ and $u=\bar w$. If the second test failed, lift the resulting nonidentity word using at most $(n+1)^2$ conjugates of $w^{\pm1}$ with conjugating words of length at most $R_*$ in the enlarged alphabet. This gives $z\in N$ with

   $$
              |z|_\Sigma\le(n+1)^2(2R_*+1)l\le r .
   $$

   Its image is nonidentity with abelian normal closure. Thus $Q_z'\le Q_z\cap C\le Z(Q_z)$, again a solution. $\blacksquare$

---

<a id="21_closures/9_tree::lem::freeze"></a>`lem::freeze` << [as::tree](#21_closures/9_tree::as::tree)

**Lemma (Preserving a centralizer on smaller rectangles).**
Let $\mathbf V\mapsto D_j(\mathbf V)\subseteq N\cap\Sigma^{L_j}$ be increasing by inclusion, with $0\le j<2J$. Write

$$
       Z_j(\mathbf V)=
           \{x\in N\cap\Sigma^r:[x,y]\in C\text{ for all }y\in D_j(\mathbf V)\}.
$$

Starting at a rectangle $\mathbf B_j$ there is a subrectangle $\mathbf B_{j+1}$ with loss of $\mathcal F$ at most $n\beta_{j+1}$ such that

$$
       Z_j(\mathbf V)=Z_j(\mathbf B_{j+1})
$$

for every $\mathbf V\subseteq\mathbf B_{j+1}$ with $\mathcal F(\mathbf V)\ge\mathcal F(\mathbf B_{j+1})-\beta_{j+1}$.

**Proof.**
While possible pass to a subrectangle at loss at most $\beta_{j+1}$ strictly enlarging the test set $Z_j$. Each time choose $x_i$ just added to that set and $y_i$ from the previous value of $D_j$ failing to commute with $x_i$ modulo $C$. Every later $y_h$ lies in the value of $D_j$ after this restriction, so $[\bar x_i,\bar y_h]=1$ for $i<h$. The chain bound gives at most $n$ such steps. On stopping, monotonicity of $D_j$ gives the equality for every indicated subrectangle. $\blacksquare$

---

<a id="21_closures/9_tree::thm::tree"></a>`thm::tree` << [as::tree](#21_closures/9_tree::as::tree)

**Theorem (Short element with normal closure of class at most two).**
Under the chain and restriction assumptions, there exists $1\ne z\in N\cap\Sigma^r$ with $[\langle z^L\rangle,\langle z^L\rangle]\le Z(\langle z^L\rangle)$.

**Proof.**

1. **Induction.** Suppose there is no solution in the sense of [tree_tests](#21_closures/9_tree::lem::tree_tests). Begin at $\mathbf B_0=(B,\ldots,B)$ with tuple $(1)$ and $D_0(\mathbf V)=D(\mathbf V)$. We will construct increasing set functions $D_j$ for $0\le j\le2J$ with

   $$
        D_j(\mathbf V)\subseteq
             N\cap\Sigma^{L_j}\cap U_{\mathbf g}(\mathbf V)^{(\lceil j/2\rceil)}
                         \quad\text{for every rectangle }\mathbf V .
   $$

   At even $j$ require also that each value is a product of at most two conjugates of elements of $D(B)$ with both the conjugator lengths and total expanded length at most $L_j$. The tuple $\mathbf g$ only grows. At each stage we keep

   $$
       D_j(\mathbf V)\not\subseteq C
       \quad\text{whenever }\mathbf V\subseteq\mathbf B_j,\quad
       \mathcal F(\mathbf V)\ge\mathcal F(\mathbf B_j)-\beta_j .
   $$

   This holds initially because every such rectangle has positive value. It has a nonsingleton coordinate and thus a nonidentity difference. If all differences lay in $C$, that element would be in $N\cap C=Z(N)$, with abelian normal closure in $L$.

   Given $j<2J$, take $\mathbf B_{j+1}$ by [freeze](#21_closures/9_tree::lem::freeze). Since $n\beta_{j+1}+\beta_{j+1}=\beta_j$, the previous noncontainment applies to this rectangle and to every subrectangle in the conclusion of that lemma. Fix $w\in D_j(\mathbf B_{j+1})\setminus C$.

2. **Even step.** For even $j$ use part 2 of [tree_tests](#21_closures/9_tree::lem::tree_tests) with $l=L_j$. In the expression for $h$ replace each occurrence of $w$ or $w^{-1}$ inside a conjugate by its representation using at most two conjugates. The inverse uses the reverse order and inverses of differences, again in $D(B)$. Each resulting conjugator has length at most $(M_*+1)L_j$. Append these at most $2q$ shifts to $\mathbf g$. Now $h\in H_{\mathbf g}$, fixed independently of all future restrictions. Put

   $$
            D_{j+1}(\mathbf V)
                 =\{[x,y^h]:x,y\in D_j(\mathbf V)\}.
   $$

   This is increasing. Normality in $H_{\mathbf g}$ gives the required increase in derived depth, using also that enlarging the tuple only enlarges the earlier subgroups. The lengths satisfy

   $$
           |h|_\Sigma\le q(2M_*+1)L_j,\qquad
           4L_j+4|h|_\Sigma\le L_{j+1}.
   $$

   For $\mathbf V$ as in [freeze](#21_closures/9_tree::lem::freeze), suppose all these commutators are in $C$. Testing by each $y^h$ in $Z_j(\mathbf V)$ then permits $x$ to range over $D_j(\mathbf B_{j+1})$. For each such $x$, test by $x^{h^{-1}}$ to extend the range of $y$ in the same way. These tests are in $N\cap\Sigma^r$ by normality and the length bounds. We have contradicted $[w,w^h]\notin C$. This proves noncontainment at the next stage.

3. **Odd step.** Use part 1 of [tree_tests](#21_closures/9_tree::lem::tree_tests) and put $a=b^g$ with $b\in D(B)$, $g\in\Sigma^n$ and $[a,w]\notin C$. Append $g$ to $\mathbf g$ and put

   $$
               D_{j+1}(\mathbf V)=\{[a,x]:x\in D_j(\mathbf V)\}.
   $$

   This preserves the required derived depth by normality since $a\in H_{\mathbf g}$. If all its values lay in $C$ on any permitted subrectangle, the equality of centralizers in [freeze](#21_closures/9_tree::lem::freeze) with the test $a$ would give $[a,w]\in C$. Finally the expression

   $$
              [a,x]=b^g (b^{-1})^{xg}
   $$

   gives the required form for the next even stage with expanded length at most $2+4n+2L_j\le L_{j+1}$. Both conjugators meet the length bound. The two factors here come from the original table, while membership in the derived group was proved using $[a,x]$.

4. **Final restriction.** The $J$ steps of each parity use a total of at most $1+(2q+1)J=d_0$ shifts including $1$, all in $\Sigma^r$. At $\mathbf B_{2J}$ use the restriction assumption for this fixed tuple to obtain $\mathbf V$ at loss at most $d_0\alpha=\beta_{2J}$. Then $D_{2J}(\mathbf V)\subseteq U_{\mathbf g}(\mathbf V)^{(J)}=1$, contradicting noncontainment. $\blacksquare$
