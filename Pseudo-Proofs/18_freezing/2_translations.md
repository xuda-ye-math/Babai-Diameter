---
namespace: 18_freezing/2_translations
imports:
  - ../1_foundations/1_notation.md
  - ../3_sections/1_setup.md
  - ../9_shifts/2_fourier.md
  - ../9_shifts/3_frequencies.md
  - 1_actions.md
---

# Short elements and rational translations

We use one set of small characters throughout the refinements of a table<sup>[table](1_actions.md#18_freezing/1_actions::as::table)</sup>. It recognizes elements with short representatives. If its common kernel is trivial, it also lets us read identities of rational matrices as identities on the abelian group.

---

<a id="18_freezing/2_translations::def::tests"></a>`def::tests` << [18_freezing/1_actions::as::table](1_actions.md#18_freezing/1_actions::as::table), [9_shifts/2_fourier::def::small_characters](../9_shifts/2_fourier.md#9_shifts/2_fourier::def::small_characters)

**Definition (Characters on the last nonzero derived subgroup).**
Put $C=\Gamma^{(t-1)}$, a nonzero abelian normal subgroup. Take generators $\mathcal X_0$ of $C$ of $\Sigma$-length at most $Z^{10}$ and put $\rho=Z^{-40}$. For any integer $a\ge 0$ put

$$
  \begin{aligned}
     \mathcal B_a&=\{x\cdot g:x\in\mathcal X_0,\ |g|_\Sigma\le a\},\\
     \Psi_a&=\Psi(\mathcal B_a,\rho)
                 =\{\psi\in\widehat C:\|\psi(y)\|_{\mathbb T}
                                   \le\rho\text{ for every }y\in\mathcal B_a\},\\
     U_a&=\bigcap_{\psi\in\Psi_a}\ker\psi .
  \end{aligned}
$$

Choose an integer $m$ in $[Z^{190},2Z^{190}]$ with $U_m=U_{m+1}$. Use the abbreviations

$$
             \Psi=\Psi_m,\qquad U=U_m,\qquad
             m_i=m-iZ^{110}\quad(0\le i\le t).
$$

---

<a id="18_freezing/2_translations::lem::short_kernel"></a>`lem::short_kernel` << [18_freezing/1_actions::as::table](1_actions.md#18_freezing/1_actions::as::table), [def::tests](#18_freezing/2_translations::def::tests)

**Lemma (One choice for all rounds).**
The indicated generators and $m$ exist. We have $U\triangleleft\Gamma$ and $m_i>Z^{189}$ throughout the range. For all $y\in C$,

$$
   \|\psi(y)\|_{\mathbb T}<1/8\quad(\psi\in\Psi)
                         \quad\Longrightarrow\quad |y|_\Sigma\le Z^{276}.
$$

In particular every element of $U$ satisfies this length bound.

**Proof.**
By part 1 of [derived_words](../3_sections/1_setup.md#3_sections/1_setup::lem::derived_words) we have $t\le\lceil4\log_2 Z\rceil$ and $C$ has generators of length at most

$$
        4^{t-1}+\frac{4Z}{3}(4^{t-1}-1)=O(Z^9)< Z^{10}.
$$

The subgroups $U_a$ increase since the character sets in [tests](#18_freezing/2_translations::def::tests) decrease. There are at most $Z/\log 2$ strict increases by the order bound, giving $m$. The bound on $t$ implies $m_i\ge Z^{190}-O(Z^{110}\log Z)>Z^{189}$.

For $s\in\Sigma$ and $\psi\in\Psi_{m+1}$ the character $x\mapsto\psi(x\cdot s)$ belongs to $\Psi_m$ since $|gs|_\Sigma\le m+1$ for $|g|_\Sigma\le m$. Thus $U_m\cdot s\subseteq U_{m+1}=U_m$ and $U$ is normal.

Finally $h(C)\le Z$. By [short_sums](../9_shifts/2_fourier.md#9_shifts/2_fourier::lem::short_sums) any $y$ satisfying the character test is a signed sum of at most $Z^5\rho^{-2}=Z^{85}$ members of $\mathcal B_m$. The $\Sigma$-length is bounded by $Z^{85}(Z^{10}+2m)\le Z^{276}$. $\blacksquare$

---

<a id="18_freezing/2_translations::def::seeds"></a>`def::seeds` << [18_freezing/1_actions::as::table](1_actions.md#18_freezing/1_actions::as::table), [18_freezing/1_actions::def::round](1_actions.md#18_freezing/1_actions::def::round), [18_freezing/1_actions::def::pairing](1_actions.md#18_freezing/1_actions::def::pairing), [def::tests](#18_freezing/2_translations::def::tests), [9_shifts/2_fourier::as::shift_input](../9_shifts/2_fourier.md#9_shifts/2_fourier::as::shift_input)

**Definition (Generators with small translates).**
Assume $U=0$. At an integer $0\le i<t$ take a round and a paired action with $B\le C$. Require a generating set $\mathcal X$ of $B$ such that, for all $x\in\mathcal X$,

$$
     |x|_\Sigma\le Z^{277},\qquad
     \|\psi(x\cdot g)\|_{\mathbb T}\le\rho
                        \quad(\psi\in\Psi,\ |g|_\Sigma\le m_i).
$$

Take the following set of characters of $B$ and the indicated lengths in the marked letters of $\mathcal F$.

$$
 \begin{aligned}
   \mathcal P &=\{(y\mapsto\psi(y\cdot g))|_B:
                    \psi\in\Psi,\ |g|_\Sigma\le m_{i+1}+Z^4\},\\
   N_0&=Z^{80},\qquad L_0=N_0/Z^3=Z^{77}.
 \end{aligned}
$$

The conjugators in this formula preserve $C$, which suffices to define the characters on $B$. The choice $g=1$ shows that $\mathcal P$ has trivial common kernel.

Use the integral group ring $\mathbb Z[\mathcal F]$. A sum $P=\sum_u a_u[u]$ acts on the right by $xP=\sum_u a_u x[u]$. Write $\|P\|_1=\sum_u|a_u|$ and let its support length be the maximum of $|u|$ over nonzero terms, with value zero for the zero sum. The ring acts on $B$ through commuting endomorphisms since the action of the words factors through $N_F$.

---

<a id="18_freezing/2_translations::def::matrices"></a>`def::matrices` << [def::seeds](#18_freezing/2_translations::def::seeds), [9_shifts/2_fourier::as::shift_input](../9_shifts/2_fourier.md#9_shifts/2_fourier::as::shift_input)

**Definition (Coordinates for translated rows).**
For the generators and characters above, use an integer $r\ge2Z$ with $r+4L_0\le N_0/2$. The data are a rational row space $V$ in a fixed basis with $1\le\dim V\le2Z$, rows $v_x$ for $x\in\mathcal X$, columns $e_\lambda$ for $\lambda\in\mathcal P$, and commuting invertible rational matrices $T_u$ representing $\mathcal F$ with $T_{uv}=T_uT_v$. For $P=\sum_u a_u[u]$ put $P(T)=\sum_u a_uT_u$. Require the following properties.

- The rows $v_xT_a$ with $|a|\le r$ span $V$ and the columns $T_c e_\lambda$ with $|c|\le r$ span its dual. For $|a|,|c|\le r+4L_0$ we have

  $$
                      |v_xT_a T_c e_\lambda|\le\rho.
  $$

- If $P$ has support length at most $2L_0$, then for $|a|\le r+L_0$ and $|c|\le r+4L_0$,

  $$
                  \lambda(x[a]P[c])\equiv v_xT_a P(T)T_c e_\lambda
                                                \pmod 1 .
  $$

  In this support range, $P(T)=0$ implies $yP=0$ for every $y\in B$. Conversely if $yP=0$ on $B$ and $\rho\|P\|_1<1$, then $P(T)=0$.

- For $|u|\le L_0$ the Euclidean operator norm satisfies $\|T_u\|\le\exp(O(Z^2))$ with an absolute implied constant.

---

<a id="18_freezing/2_translations::lem::coordinates"></a>`lem::coordinates` << [def::seeds](#18_freezing/2_translations::def::seeds), [def::matrices](#18_freezing/2_translations::def::matrices), [18_freezing/1_actions::def::pairing](1_actions.md#18_freezing/1_actions::def::pairing)

**Lemma (A single rational representation).**
For every choice of data in [seeds](#18_freezing/2_translations::def::seeds), coordinates as in [matrices](#18_freezing/2_translations::def::matrices) exist.

**Proof.**
The free group action on $B$ is by automorphisms. We have $h(B)\le Z$ and $\mathcal X$ itself generates $B$. If $|u|\le N_0$ then $|\tau(u)|_\Sigma\le2Z^{96}$ by [pairing](1_actions.md#18_freezing/1_actions::def::pairing). For the conjugator $g$ defining $\lambda\in\mathcal P$ we have

$$
     |\tau(u)g|_\Sigma\le 2Z^{96}+m_{i+1}+Z^4\le m_i,\qquad
     \|\lambda(x[u])\|_{\mathbb T}
            =\|\psi(x\cdot(\tau(u)g))\|_{\mathbb T}\le\rho .
$$

Thus [shift_input](../9_shifts/2_fourier.md#9_shifts/2_fourier::as::shift_input) holds with local scale $Z$, length $N_0\ge Z^{20}$ and tolerance $\rho\le Z^{-8}$. Apply [shift_space](../9_shifts/2_fourier.md#9_shifts/2_fourier::lem::shift_space). Since $B\ne0$ and $\mathcal P$ has trivial common kernel, some character is nontrivial, so $V\ne0$.

In the basis given by part 3 of that lemma take $e_\lambda$ to represent evaluation at the coordinate $(1,\lambda)$. Part 1 identifies $T_c e_\lambda$ with evaluation at $(c,\lambda)$ and the displayed scalar $v_xT_a T_c e_\lambda$ with the lift of $\lambda(x[ac])$ to $[-\rho,\rho]$. Separation by the inner coordinates is equivalent to spanning by the corresponding columns.

Part 2 gives the congruence and both implications for ring elements, since $\mathcal P$ separates $B$. Every commutator of two marked letters acts trivially on $B$ and has length at most $4\le L_0$. Part 2 therefore makes its matrix the identity, proving commutativity. $\blacksquare$

---

<a id="18_freezing/2_translations::lem::spectrum"></a>`lem::spectrum` << [18_freezing/1_actions::as::table](1_actions.md#18_freezing/1_actions::as::table), [18_freezing/1_actions::def::pairing](1_actions.md#18_freezing/1_actions::def::pairing), [def::seeds](#18_freezing/2_translations::def::seeds), [def::matrices](#18_freezing/2_translations::def::matrices)

**Lemma (Orders and Jordan blocks of short words).**
Use the rational matrices above and put $D_0=\lceil e^{4w}\rceil$. For every word $b\in\mathcal F$ with $|b|\le Z^5$, the matrix $T_b$ has at most $D_0$ distinct eigenvalues. They are roots of unity of orders at most $2D_0^2$, and the Jordan blocks have size at most $D_0$.

**Proof.**

1. **A relation from the blocks.**
   We have $2\le D_0\le Z^{1/1000}$ eventually since $w=o(\log Z)$. By [short_relation](../9_shifts/3_frequencies.md#9_shifts/3_frequencies::lem::short_relation) with parameter $e^w$, choose a monic polynomial

   $$
                 f(T)=\sum_{\nu=0}^{D_0-1} a_\nu T^\nu,
                 \qquad a_\nu\in\{0,1,-1\},
   $$

   divisible by every $T^l-1$ for $1\le l\le e^w$. Fix $x\in\mathcal X$ and write $g_\nu=\tau(b^\nu)$. Since $|b^\nu|\le Z^5D_0<Z^{80}$, [pairing](1_actions.md#18_freezing/1_actions::def::pairing) gives $|g_\nu|_\Sigma\le 2Z^{21}D_0$ and $\sigma(g_\nu)=\sigma(\tau(b))^\nu$.

   We have $|x|_\Sigma\le Z^{277}$. The two multiplications in $x[b^\nu]=g_\nu^{-1}xg_\nu$ are therefore in the model domain. By the block approximations,

   $$
         \|\pi(x[b^\nu])-\mathcal U(g_\nu)^*Z_x\mathcal U(g_\nu)\|
             \le 2Z^{-1000}+2Z^{-80}+Z^{-75}.
   $$

   On a block $E$ the latter operator is scalar with the value of $Z_x$ on $\sigma(\tau(b))^\nu E$. This depends only on $\nu$ modulo a cycle length $l\le d\le e^w$. The sum of $a_\nu$ in each residue class modulo $l$ is zero, by reducing $f$ modulo $T^l-1$. Thus the product of these operators with exponents $a_\nu$ is the identity.

2. **From the relation to roots of unity.**
   The product representing $xf([b])$ and all prefixes of the displayed conjugates and their signed product have $\Sigma$-length at most

   $$
                  D_0(Z^{277}+4Z^{21}D_0)< Z^{280}.
   $$

   By the [model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model) error rule, the distance of $\pi(xf([b]))$ from the identity is $O(D_0 Z^{-75})=o(1)$. The gap in [table](1_actions.md#18_freezing/1_actions::as::table) gives $xf([b])=0$. As $\mathcal X$ generates $B$, the endomorphism $f([b])$ vanishes on $B$.

   Its support length is at most $D_0 Z^5<2L_0$, and $\rho\|f([b])\|_1\le\rho D_0<1$. Thus [matrices](#18_freezing/2_translations::def::matrices) gives $f(T_b)=0$. In the same basis $\|T_b^\nu\|\le\exp(O(Z^2))$ for $1\le\nu\le Z^6$ since $|b^\nu|\le Z^{11}<L_0$. Apply [finite_frequencies](../9_shifts/3_frequencies.md#9_shifts/3_frequencies::lem::finite_frequencies) to the invertible rational matrix $T_b$ with local parameter $Z$ and degree bound $D_0$. This gives all the assertions. $\blacksquare$
