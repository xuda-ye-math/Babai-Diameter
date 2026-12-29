---
namespace: 16_depth/5_depth
imports:
  - ../1_foundations/1_notation.md
  - ../3_sections/1_setup.md
  - ../10_scales/1_parameters.md
  - ../10_scales/3_soluble_depth.md
  - ../11_residuals/2_quotients.md
  - 1_images.md
  - 2_trees.md
  - 3_records.md
  - 4_codes.md
---

# A large subtable of small derived length

We use a bound for the sizes of balls at large radii to rule out many short root values. In each application the alphabet is the set of left differences of the current table. All these alphabets are contained in the first one.

---

<a id="16_depth/5_depth::lem::round"></a>`lem::round` << [16_depth/1_images::as::table](1_images.md#16_depth/1_images::as::table), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Lemma (One reduction of derived length).**
Use a normalized table with $\beta=h(\mathcal B)$, $\Sigma=\mathcal B^{-1}\mathcal B$, $L=\langle\Sigma\rangle$ and $k=\log P$. Let $(D_v)$ be increasing balls in $Q$ such that

$$
 \begin{gathered}
         f=h(D_1)\ge b_*,\qquad
         h(D_v)\le f v^{1/\ell}\quad(R^{1200}\le v\le U_*),\\
         \Sigma\subseteq D_{R^{1170}},\qquad \beta\ge f/(2W^5).
 \end{gathered}
$$

Put $p_0=\log f$, $C_0=10^5$ and $C_1=100C_0$. Suppose

$$
                 \ell<A\le p_0,\qquad \operatorname{dl}L\le C_1 A .
$$

Set $A_+=\max(\ell,A^{3/5})$. For all sufficiently large indices there is $E\subseteq\mathcal B$ such that

$$
         h(E)\ge(1-3k^{-9})\beta,\qquad
         \operatorname{dl}\langle E^{-1}E\rangle\le C_1 A_+ .
$$

The threshold for the index is uniform in the table, the balls and $A$.

**Proof.**

1. **Uniform estimates.**
   By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) and the definition of $b_*$,

   $$
   \begin{gathered}
       \sqrt j\,\ell+\log\log 2\le p_0\le W\log 2,
       \qquad \log\beta\ge p_0-5\ell-\log2,\\
       \log k\sim\ell=o(p_0),\qquad W=o(k).
   \end{gathered}
   $$

   The upper bound uses $f\le h(Q)<Y$. Thus $A_+\ge\ell\to\infty$ and

   $$
       A_+\le\max(\ell,p_0^{3/5})=o(p_0),\qquad
       \frac{\sqrt{C_1 A}}{A_+}\le\sqrt{C_1}\,\ell^{-1/10}=o(1).
   $$

   These estimates hold over the full range of $A$ with the constants already fixed.

2. **Selection and height.**
   Take permutation data by [graph_image](1_images.md#16_depth/1_images::lem::graph_image). Choose $E$ by [selection](3_records.md#16_depth/3_records::lem::selection). Then

   $$
       \beta-h(E)\le 2\beta k^{-10}\log d_0+\log2
                    \le3\beta k^{-9},
   $$

   since $\log d_0\le k$ and $\log\beta/\log k\to\infty$. Let $\tau=\operatorname{dl}\Phi_E$ be the derived length of the normal closure in the permutation group<sup>[records](3_records.md#16_depth/3_records::def::records)</sup>. By the two comparisons in the permutation data<sup>[graph](1_images.md#16_depth/1_images::def::graph)</sup>,

   $$
   \begin{aligned}
       \tau&\le\operatorname{dl}\Theta\le\operatorname{dl}L\le C_1 A,\\
       \operatorname{dl}\langle E^{-1}E\rangle
          &\le\operatorname{dl}\langle(E^{-1}E)^L\rangle
             \le \tau+\lceil20\ell\rceil+2 .
   \end{aligned}
   $$

   If $\tau=0$, then $\lceil20\ell\rceil+2\le C_1 A_+$ gives the result. For $\tau>0$ take $a,t,i$ from the orbit partitions<sup>[orbit_parameters](4_codes.md#16_depth/4_codes::def::orbit_parameters)</sup> of $\Phi_E$ on the blocks and set

   $$
          r=\lceil C_0(i+t+A_++\log k)\rceil,\qquad J=i+r .
   $$

   We have $t\le a=\lceil\sqrt{\tau}\rceil\le A_+$ eventually by step 1. Since $\max(2,d_0)\le P$ and $\log k\sim\ell$,

   $$
       c(\max(2,d_0))\le(6/\log2)\log k+O(1)\le12\ell .
   $$

   Hence $i\le15A_+$, $r\le20C_0 A_+$ and $J\le21C_0 A_+=o(p_0)$. In particular $J\le W$ and $r\ge10^5(i+t)$. If $\tau\le J$, the comparison gives the desired bound since

   $$
           J+\lceil20\ell\rceil+2\le C_1 A_+ .
   $$

3. **Lower bound if $\tau>J$.**
   Suppose $\tau>J$. Put $n_1=\lfloor\beta k^{-40}2^{-r/4}\rfloor$. We have

   $$
     \log(\beta k^{-40}2^{-r/4})
        \ge p_0-5\ell-\log2-40\log k-(r/4)\log2
        =p_0-o(p_0)\longrightarrow\infty .
   $$

   Also $4^J=o(\beta k^{-40})$ by $J=o(p_0)$, and $n_1=o(\beta k^{-40})$ since $r\to\infty$. Hence $4^J+n_1\le n_*$ for the record limit<sup>[records](3_records.md#16_depth/3_records::def::records)</sup>. For the extension error we obtain

   $$
   \begin{aligned}
       2^{r/8}\zeta(4^J+n_1)
        &\le40\left(
           \frac{2^{r/8}(1+4^J)k^{11}}{\beta}
             + k^{-29}2^{-r/8}+2^{r/8}P^{-50}\right)\\
        &\le40\left(
           \exp(-p_0+o(p_0))
             + k^{-29}2^{-r/8}+P^{-50+o(1)}\right)=o(1).
   \end{aligned}
   $$

   Indeed the logarithm of the first numerator is $O(r+J+\log k)=o(p_0)$, and $r=o(k)$. Thus the error is at most $\alpha/2$ eventually. Since $n_1\ge\beta k^{-40}2^{-r/4}/2$ eventually, [root_count](4_codes.md#16_depth/4_codes::lem::root_count) gives

   $$
        h(\Sigma^{s_J})
           \ge(\alpha/2)\,2^{r/2} n_1
           \ge(\alpha/4)\,\beta k^{-40}2^{r/4}.
   $$

4. **Comparison with the sizes of balls.**
   The word length<sup>[tree](2_trees.md#16_depth/2_trees::def::tree)</sup> satisfies

   $$
      \log s_J
         \le2J\log4+\log J+\log k+O(1)
         \le100C_0 A_+ .
   $$

   The first inequality uses $\omega_J\le 2\cdot10^4\alpha^{-1}4^J k$ and $1+2J\omega_J\le3J\omega_J$. For the last inequality use $J\le21C_0 A_+$, $\log J\le\ell$ and $\log k\le2\ell$. Set

   $$
                 v=\max(R^{1200},R^{1170}s_J).
   $$

   By the ball product rule<sup>[balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)</sup>, $\Sigma^{s_J}\subseteq D_v$. Also

   $$
         \log v\le1200\log R+100C_0 A_+=O(W),\qquad
         \frac{\log v}{\ell}=O(j)+O(C_0 A_+/\ell)=o(A_+).
   $$

   Here $j\le\sqrt{\log\ell}$ and $A_+\ge\ell$, so the last estimate is uniform even when $A_+=\ell$. We have $v\le U_*$ eventually. The growth hypothesis and the lower bound for $\beta$ give

   $$
            h(\Sigma^{s_J})\le f v^{1/\ell}
                    \le 2\beta W^5\exp(o(A_+))
                    \le \beta\exp(6A_+).
   $$

   This contradicts step 3, because

   $$
       (r/4)\log2-40\log k-6 A_+
        \ge (C_0(\log2)/4-40)\log k
             +(C_0(\log2)/4-6)A_+\longrightarrow+\infty .
   $$

   Therefore $\tau\le J$, as required. $\blacksquare$

---

<a id="16_depth/5_depth::prop::table_depth"></a>`prop::table_depth` << [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Proposition (Derived length of the left differences of a large subtable).**
Use the fixed original data and an admissible quotient $Q$. Let $(D_v)$ be increasing balls in $Q$ with

$$
         f=h(D_1)\ge b_*,\qquad
         h(D_v)\le f v^{1/\ell}\quad(R^{1200}\le v\le U_*).
$$

Suppose $B\subseteq Q$ is nonempty and satisfies

$$
              h(B)\ge f/W^5,\qquad B^{-1}B\subseteq D_{R^{1170}} .
$$

Assume every element of $B^{-1}B$ has original length at most $P^6$ and $\langle B^{-1}B\rangle$ is soluble. For all sufficiently large indices there exists $B_*\subseteq B$ with

$$
       h(B_*)\ge\big(1-(\log P)^{-6}\big)h(B),\qquad
       \operatorname{dl}\langle B_*^{-1}B_*\rangle\le10^7\ell .
$$

**Proof.**
Put $p_0=\log f$, $k=\log P$, $b=h(B)$ and $C_1=10^7$. Apply [initial_depth](../10_scales/3_soluble_depth.md#10_scales/3_soluble_depth::cor::initial_depth) in the section $Q$ to the generating set $B^{-1}B$ in $D_{R^{1170}}$. This gives

$$
              \operatorname{dl}\langle B^{-1}B\rangle
                         \le10^4p_0\le C_1p_0 .
$$

Start at $A_0=p_0$ and while $A_l>\ell$ put $A_{l+1}=\max(\ell,A_l^{3/5})$. By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) we have $\ell=o(p_0)$ and $p_0\le W\log2$. Hence the first index $l_*$ with $A_{l_*}=\ell$ is $O(\log\ell)$. Indeed before that index $\log A_l=(3/5)^l\log p_0$ and $\log p_0\le\ell$.

Take $B_0=B$. Suppose $B_l\subseteq B$ has been obtained with $h(B_l)\ge b/2$ and left differences generating a group of derived length at most $C_1 A_l$, where $l<l_*$. Choose $x_l\in B_l$ and take the normalized table<sup>[table](1_images.md#16_depth/1_images::as::table)</sup>

$$
                 \mathcal B=x_l^{-1}B_l,\qquad
                 \mathcal B^{-1}\mathcal B=B_l^{-1}B_l\subseteq B^{-1}B.
$$

It contains $1$, and its differences retain the original length and ball bounds. Its generated group is a subgroup of the initial soluble group. We have $\beta=h(B_l)\ge f/(2W^5)$, so [round](#16_depth/5_depth::lem::round) applies with $A=A_l$. For the resulting $E$ put $B_{l+1}=x_l E\subseteq B_l$. Then

$$
       h(B_{l+1})\ge(1-3k^{-9})h(B_l),\qquad
       \operatorname{dl}\langle B_{l+1}^{-1}B_{l+1}\rangle
               =\operatorname{dl}\langle E^{-1}E\rangle\le C_1 A_{l+1}.
$$

At every prefix of this construction the total decrease of log size is at most $3l_* k^{-9}b$, since every $h(B_l)\le b$. Since $\log k\sim\ell$, we have $3l_*=O(\log\ell)=o(k^3)$, so the loss is at most $k^{-6}b<b/2$ eventually. Thus the induction continues to $l_*$, and $B_*=B_{l_*}$ has both claimed properties. $\blacksquare$
