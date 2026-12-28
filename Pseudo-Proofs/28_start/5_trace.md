---
namespace: 28_start/5_trace
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
---

# Simultaneous tests in an orbit of factors

An automorphism may permute the factors. Commuting it with an inner automorphism gives an inner element, to which we can apply a test in a single coordinate. The second lemma shortens a common conjugator before a smaller model is used.

---

<a id="28_start/5_trace::lem::common"></a>`lem::common` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Lemma (One coordinate detects a fixed fraction).**
Let $D=\prod_{i\in I}T_i$ be a product of nonabelian simple groups. Regard $D$ as its own group of inner automorphisms and let $D\le L\le\operatorname{Aut}(D)$. Take symmetric generating sets $\Omega$ of $L$ and $\mathcal C$ of $D$, both containing $1$, with $\mathcal C\subseteq\Omega^{\lfloor\gamma\rfloor}$. Fix an integer $m\ge1$ and $s\ge1$.

Suppose a coordinate $i$ is classical of sufficiently large natural dimension at most $X$. Assume that for $x\in\Omega^{\lfloor s\rfloor}$ and $u\in\mathcal C^m$ every nonidentity $[x,u]$ has nonidentity $i$-coordinate. For nonidentity $x_1,\ldots,x_m,z$ in $\Omega^{\lfloor s\rfloor}$, a single $g$ satisfies

$$
       |g|_\Omega\le (X^{4m}+m+1)\gamma,\qquad
       [x_j,z^g]\ne1\quad\text{for at least }m/24\text{ indices}.
$$

**Proof.**
An automorphism commuting with every inner automorphism fixes all elements, since $Z(D)=1$. For each $x_j$ choose a noncommuting letter of $\mathcal C$. In order, independently keep or omit each chosen letter with probabilities $1/2$ and form the product $u$. For any fixed $j$, condition on all choices except the last letter that fails to commute with $x_j$. The two products differ by a right factor which does not commute with $x_j$, since the subsequent letters do commute with it. Thus at least one of the two products fails to commute with $x_j$.

By expectation fix $u$ with at least $m/2$ nonidentity $[x_j,u]$. Choose $v\in\mathcal C$ with $[z,v]\ne1$. These nonidentity commutators belong to $D$ and are nontrivial at $i$. Apply [simultaneous](../1_foundations/3_classical.md#1_foundations/3_classical::lem::simultaneous) in $T_i$ with the image of $\mathcal C$, and lift the word. There is $b\in\mathcal C^{\lfloor X^{4m}\rfloor}$ with $[[x_j,u],[z,v]^b]\ne1$ for at least $m/6$ indices.

For each such index at least one of $g=b,bv,u^{-1}b,u^{-1}bv$ works. Otherwise $x_j,x_j^u$ would both centralize $z^b,z^{bv}$. This would make $x_j(x_j^u)^{-1}$ commute with $z^b(z^{bv})^{-1}$, contrary to the choice of the index. One candidate works for at least $m/24$ indices, and all have the claimed length. $\blacksquare$

---

<a id="28_start/5_trace::lem::shorten"></a>`lem::shorten` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Short simultaneous witnesses).**
Let $J$ be a symmetric generating set containing $1$, with word balls $B_v$. Suppose there is a local unitary model $\pi$ on $B_{20(s+a)}$ of dimension $d$, error at most $\epsilon_0$ and operator separation $\|\pi(y)-I\|\ge c>0$ at each nonidentity element for a fixed $c$. Here $s,a\ge1$. Let $m\ge1$ be fixed, with $\epsilon_0^2d^{3m+1}=o(1)$.

Given $x_1,\ldots,x_m,z\in B_s$, suppose some $g_*\in B_a$ satisfies

$$
                [x_h,z^{g_*}]\ne1\qquad (1\le h\le m).
$$

The same conditions hold for some $g$ of $J$-length $O_{m,c}(d^{3m+1})$. Entries in the list may repeat.

**Proof.**

1. **Deleting a segment.**
   Take a shortest word $g=g_1\cdots g_b$ satisfying all the tests. Thus $b\le a$. For $0\le i\le b$ use the prefix $p_i=g_1\cdots g_i$ and the suffix $s_i=g_{i+1}\cdots g_b$. We have $p_i s_i=g$. For $i<j$, the word $p_i s_j$ is shorter, so some $x_h$ commutes with $z^{p_i s_j}$.

2. **Linearizing each test.**
   Give the space of $d$ by $d$ matrices the norm $|Z|=d^{-1/2}\|Z\|_2$. Define

   $$
      \begin{aligned}
      Z_j&=\pi(s_j)\pi(z)\pi(s_j)^*,\\
      D_{h,i}(Z)&=\pi(x_h)\pi(p_i)Z\pi(p_i)^*
                      -\pi(p_i)Z\pi(p_i)^*\pi(x_h).
      \end{aligned}
   $$

   Then $|Z_j|=1$ and the induced norm of $D_{h,i}$ is at most two. For $i\le j$ we have

   $$
       \left|\,|D_{h,i}(Z_j)|-
           |\pi([x_h,z^{p_i s_j}])-I|\,\right|\le12\epsilon_0 .
   $$

   Indeed right multiplication by the adjoints of $\pi(x_h)$ and $\pi(p_i)Z_j\pi(p_i)^*$ in that order gives the multiplicative commutator minus $I$. The expanded product has twelve factors, using $\pi(p_i)$ and $\pi(s_j)$ as single matrices. Every prefix has radius at most $4s+4a$, so the product estimate for a [model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model) applies. The normalized norm is bounded by the operator norm.

   On the diagonal the normalized norm of the group matrix minus $I$ is at least $c/\sqrt d$ by operator separation. Thus $|D_{h,i}(Z_i)|\ge c/(2\sqrt d)$ eventually. For $i<j$ some factor has $|D_{h,i}(Z_j)|\le12\epsilon_0$.

3. **Combining the tests.**
   Choose a norm one linear functional $\psi_{h,i}$ taking the value $|D_{h,i}(Z_i)|$ at $D_{h,i}(Z_i)$. In the Hilbert tensor power of dimension $d^{2m}$ use

   $$
      v_j=Z_j^{\otimes m},\qquad
      \ell_i=\bigotimes_{h=1}^m(\psi_{h,i}\circ D_{h,i}).
   $$

   The vector norms are one and the functional norms are at most $2^m$. We have

   $$
      |\ell_i(v_i)|\ge(c/2)^m d^{-m/2},\qquad
      |\ell_i(v_j)|\le 12\cdot 2^{m-1}\epsilon_0\quad(i<j).
   $$

4. **Comparing determinants.**
   If there are at least $n=\lceil A d^{3m+1}\rceil$ indices for a fixed $A$, restrict to the first $n$. Write $D=d^{2m}$ and $B_i=I+\sum_{j>i}v_jv_j^*$ on this restricted space. For every $i$,

   $$
       \ell_i B_i\ell_i^*\le 4^m+n(12\cdot 2^{m-1}\epsilon_0)^2
                       \le4^m+1
   $$

   eventually. Cauchy–Schwarz applied to $\ell_i B_i^{1/2}$ and $B_i^{-1/2}v_i$ gives $v_i^* B_i^{-1}v_i\ge c_m d^{-m}$ with $c_m=(c/2)^{2m}/(4^m+1)>0$. This bounds $\det(B_i+v_i v_i^*)/\det B_i=1+v_i^*B_i^{-1}v_i$ from below. Multiply the ratios and use the arithmetic–geometric mean inequality on the final eigenvalues to get

   $$
       (1+c_m d^{-m})^n\le(1+n/D)^D.
   $$

   Taking logarithms and dividing by $D$ gives $A d\log(1+c_m)\le \log(2+A d^{m+1})$, using concavity. The right side is at most $\log(2+A)+(m+1)\log d$, a contradiction for sufficiently large fixed $A$ uniformly over $d\ge1$. $\blacksquare$
