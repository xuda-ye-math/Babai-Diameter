---
namespace: 23_return/4_return
imports:
  - ../22_caps/1_windows.md
  - ../22_caps/20_phases.md
  - 1_columns.md
  - 2_blocks.md
  - 3_energy.md
---

# Returning at a fixed displacement

Use the joint data and the displacement scales<sup>[output](../22_caps/20_phases.md#22_caps/20_phases::def::output), [return_scales](2_blocks.md#23_return/2_blocks::def::return_scales)</sup>. Keep $V_a=V'_{r_0a}$, $h(A)=\log|A|$ and $\partial A=A^{-1}A$. Powers of a symmetric set containing $1$ include all shorter words.

---

<a id="23_return/4_return::def::masks"></a>`def::masks` << [23_return/1_columns::def::retained](1_columns.md#23_return/1_columns::def::retained), [23_return/2_blocks::def::return_scales](2_blocks.md#23_return/2_blocks::def::return_scales)

**Definition (Deleting one block at a time).**
Start with the sum $J_0$ of the retained blocks. Choose an order and remove one whole block at a time, writing the resulting sums as $J_1,\ldots,J_\ell=0$. For $0\le j\le\ell$ and $1\le R\le R_{\rm ret}$ put

$$
      F_j(R)=\{x\in V_{2R}:r_{J_j}(x)\le s_c\}.
$$

They are symmetric since $\pi(x^{-1})=\pi(x)^*$ and $\|(\pi(x)^*-I)J_j\|_2=\|(\pi(x)-I)J_j\|_2$. They increase with $R$ and $j$. For $j<\ell$ put $J_j^+=J_{j+1}$, and put $J_\ell^+=0$.

---

<a id="23_return/4_return::lem::overlap"></a>`lem::overlap` << [def::masks](#23_return/4_return::def::masks), [22_caps/1_windows::def::windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows)

**Lemma (A difference in the prescribed ball).**
Let $\mathfrak A\le T$ contain $\mathcal D$, let $1\le R\le R_{\rm ret}$ and $m\ge f/K^c$ for some fixed $c>0$. Suppose

$$
 \begin{gathered}
 h(\mathfrak A\cap V_{2vR})-h(\mathfrak A\cap V_R)=o(m),\\
           h(\mathfrak A\cap V_L)\log v=o(m\log N_{\rm av}).
 \end{gathered}
$$

Consider any nonempty $\mathcal X\subseteq\mathfrak A\cap V_{vR/4}$ with

$$
                 r_{J_j^+}(x)\le v s_c\qquad(x\in\mathcal X).
$$

If $h(\mathcal X)\ge m$, two distinct elements have $x^{-1}y\in\mathfrak A\cap F_j(R)$. The same holds for $xy^{-1}$ with a possibly different pair. In all cases some $x_0\in\mathcal X$ satisfies

$$
              |\mathcal X\cap x_0 F_j(R)|\ge e^{-m}|\mathcal X|,
$$

and similarly for a right translate.

**Proof.**
By [scales](2_blocks.md#23_return/2_blocks::lem::scales), $r_{J_j}(x)\le v s_c+2\sqrt{R_b}\le2v s_c$ since the added block has rank at most $R_b$. Suppose $h(\mathcal X)\ge m$ and the assertion on left differences fails. For each $x$ there are $|\mathfrak A\cap V_R|$ elements $g$ of $\mathfrak A\cap V_{2vR}$ with $gx\in V_R$. Thus for some $g$ we can keep a subset $\mathcal X_0$ of log size at least $m-o(m)$ with $g\mathcal X_0\subseteq V_R$.

The left differences of this subset lie in $V_{2R}$. Hence the matrices $\pi(x)J_j$ for $x\in\mathcal X_0$ are pairwise separated by at least $s_c-o(s_c)$ in Hilbert–Schmidt norm. Indeed
$\|\pi(x)^*\pi(y)-\pi(x^{-1}y)\|\le P^{-C}$ and $P^{-C}\sqrt d=o(s_c)$. They all lie in a ball of radius $2v s_c$ around $J_j$.

Put $l=\lceil\log_{5/3}(16v)\rceil$. In the current ball of radius $u$ take a maximal $3u/5$-separated subset of the current matrices. If its log size is less than $m/(3l)$, one ball of radius $3u/5$ covers a proportion at least $e^{-m/(3l)}$ of them. Restrict to that ball. If this continues for $l$ steps there are still at least $e^{m/2}$ matrices in a ball of diameter at most $s_c/4$, which is impossible.

We therefore have a separated set of log size at least $m/(3l)$ in a ball of radius $u$ with $s_c/8\le u\le2v s_c$. Left divide by one of its elements. The resulting group elements lie in $\mathfrak A\cap V_{vR_{\rm ret}}$.

Their displacement is at most $2u+o(s_c)$, and their separation at least $3u/5-o(s_c)$ since the left multiplier is represented up to error $P^{-C}$ by one fixed unitary. Taking $r=11u/20$ and $b=m/(6l)$ contradicts [separation](3_energy.md#23_return/3_energy::lem::separation). Here $l=O(\log v)$ and $b\ge f/K^{c+1}$.

Apply the same argument to inverses for right differences. Finally a maximal subset with all distinct left differences outside $F_j(R)$ has size less than $e^m$, and its translates of $F_j(R)$ cover $\mathcal X$ by symmetry. The right version follows by inversion. $\blacksquare$

---

<a id="23_return/4_return::lem::delete"></a>`lem::delete` << [def::masks](#23_return/4_return::def::masks), [22_caps/20_phases::def::output](../22_caps/20_phases.md#22_caps/20_phases::def::output)

**Lemma (Displacement after deleting letters).**
For a sum $J$ of retained blocks, take a word $u$ of length $l\le v$ in letters of $V_{2 R_{\rm ret}}$. Delete some letters $x$ with $r_J(x)\le s_c$. If every undeleted letter belongs to $\mathcal D$ and the undeleted word equals $1$, then

$$
                            r_J(u)\le l s_c+o(s_c).
$$

**Proof.**
Use products of the unitary matrices of the letters, at total error at most $2vP^{-C}\sqrt d=o(s_c)$ at the two endpoints by [scales](2_blocks.md#23_return/2_blocks::lem::scales). All prefixes belong to $V_L$. Delete letters from right to left. At each deletion the suffix matrix $M$ consists entirely of undeleted letters, so by [partition](1_columns.md#23_return/1_columns::lem::partition) its commutator with $J$ has Hilbert–Schmidt norm at most $vP^{-40}\sqrt d$. The change on the selected columns has norm

$$
        \|(\pi(x)-I)M J\|_2
                     \le r_J(x)+2vP^{-40}\sqrt d.
$$

Summing and using $v=P^{o(1)}$ and [scales](2_blocks.md#23_return/2_blocks::lem::scales) proves the assertion. $\blacksquare$
