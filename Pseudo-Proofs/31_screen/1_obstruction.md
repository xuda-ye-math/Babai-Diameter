---
namespace: 31_screen/1_obstruction
imports:
  - ../1_foundations/1_notation.md
  - ../6_diameter/2_socle.md
  - ../9_commuting/1_diagonal.md
  - ../13_moments/1_tests.md
  - ../13_moments/3_detection.md
  - ../17_extraction/1_commuting.md
  - ../18_compression/1_compression.md
  - ../29_support/1_classes.md
  - ../29_support/2_models.md
  - ../29_support/3_blocks.md
  - ../30_models/8_tables.md
---

# Two moment estimates on a single orbit

The long model forces a large intersection with a centralizer. We use that intersection to find a commuting set. The short model gives a dimension bound on that set, because we may choose its basis after the set is known.

---

<a id="31_screen/1_obstruction::lem::obstruction"></a>`lem::obstruction` << [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing), [29_support/1_classes::def::classes](../29_support/1_classes.md#29_support/1_classes::def::classes), [29_support/2_models::def::active](../29_support/2_models.md#29_support/2_models::def::active), [29_support/3_blocks::def::blocks](../29_support/3_blocks.md#29_support/3_blocks::def::blocks), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [6_diameter/2_socle::def::socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle)

**Lemma (Incompatible centralizer bounds).**
For a passing table take an active representative $i$ of a retained block. In $L_i$ let $V'_s\subseteq\Omega_i^{\lfloor s\rfloor}$ be increasing balls. Suppose there are integers $z,q'$ such that

$$
  1\le z,\qquad z e(.4)\le q'\le e(.48),\qquad
  h(V'_s)\sim f_*\asymp f\qquad (z\le s\le ze(.4))
$$

uniformly in $s$. For $1\ne y\in V'_{q'}$ put $C(y)=C_{L_i}(y)\cap V'_{q'}$. It is impossible to have both

$$
   h(q_{\langle C(y)\rangle}C(y))=o(f/K^2),\qquad h(C(y))\le f/K^{.116}
$$

uniformly in $y$, where $q_H$ denotes the quotient by the soluble radical of $H$.

**Proof.**
By [cost](../29_support/1_classes.md#29_support/1_classes::lem::cost) we have $\log f=k+O(L)=o(K)$ and $\log f\ge K^{.524}/2$.

**A large intersection.** Take the long model of [orbit](../29_support/2_models.md#29_support/2_models::lem::orbit) on $\Omega_i^{\lfloor X^{9002}\rfloor}$. Write $d_+$ for its dimension and $\gamma_+>0$ for its absolute trace gap. Thus

$$
 d_+\le X^3,\qquad \log(2+d_+/f)=O(L),\qquad \epsilon_+\le X^{-1000}.
$$

The images of distinct $x,y\in V'_z$ are separated by at least $\sqrt{2\gamma_+}-\epsilon_+$ in normalized Hilbert–Schmidt norm, by the trace gap on $x^{-1}y$. Packing disjoint balls of a fixed radius about these unit vectors in real dimension $2d_+^2$ gives $f_*\ll d_+^2$. In particular $d_+\to\infty$.

Use this model on the balls $V'_{zs}$ and put

$$
 W_d=\log(2d_+),\qquad u_0=z\lceil K^{20}\rceil .
$$

Then $W_d=O(K)$, $W_d^2=o(f_*)$, $zW_d^6\le u_0<ze(.4)$ and $\epsilon_+\le e^{-100W_d}$. If every $1\ne y\in V'_{u_0}$ satisfies $h(C(y)\cap V'_{u_0})\le f/K^2$, the hypotheses of [screen](../13_moments/1_tests.md#13_moments/1_tests::as::screen) hold since $f/K^2=o(f_*/W_d)$. This contradicts part 2 of [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection).

**A commuting set.** Choose a violating $y$. In $C(y)\cap V'_{u_0}$ take a largest fiber modulo the radical of $\langle C(y)\rangle$ and left multiply by the inverse of one of its members. This gives a subset $Z$ of a soluble group with

$$
          Z\subseteq V'_{2u_0},\qquad b=h(Z)\ge3f/(4K^2).
$$

Here we used the first centralizer bound. All words of length at most $X^{9000}$ on the symmetrization of $Z$ lie in the long model since $2u_0=X^{o(1)}$. Also $h(L_i)\le X$. Apply [abelian](../17_extraction/1_commuting.md#17_extraction/1_commuting::lem::abelian) to this long model with $W=K^{.51}$. Its conditions follow from

$$
 \log K=o(W),\qquad W=o(\log b),\qquad
 \log(2+d_+/b)=O(L+\log K)=o(W).
$$

The log length is $O(W^{2/3}\log^{1/3}(2+W)+\log(2K))=o(K^{.35})$. Hence there is a pairwise commuting set $A$ satisfying

$$
      A\subseteq V'_{r_A},\qquad r_A=2u_0e(.35),\qquad
      h(A)\gg b/\log^2(2+d_+/b)\gg f/K^4 .
$$

**The short model.** Put $b_1=ze(.4)$ and $W_0=K^{.110}$. Then

$$
      r_A W_0^6<b_1,\qquad 10b_1<e(.513).
$$

By [injective](../29_support/3_blocks.md#29_support/3_blocks::lem::injective) the ball $V'_{b_1}$ lifts uniquely in the corresponding ball of $T_i^0$. All multiplicative relations $xy=z'$ among its members hold for these lifts by injectivity on the doubled ball. For the same reason the lifts of $A$ commute pairwise. On the lifted ball use the unitary representation and projection with fixed absolute trace gap from [models](../30_models/8_tables.md#30_models/8_tables::prop::models). The projection has rank $1\le p\le5f\exp(K^{.109})$ and its additive commutators with these unitaries have Hilbert–Schmidt norm at most $e^{-K^{.513}}\sqrt p$.

Apply [joint](../18_compression/1_compression.md#18_compression/1_compression::lem::joint) with the lifted commuting set, the identity as the only additional element required to preserve each block, and $\tau=\exp(-K^{.2})$. Indeed $10^6 e^{-K^{.513}}\log(4p)\le\tau^4$. This gives unitaries on dimension $p$ preserving the identity and inverses and simultaneously diagonal on $A$. Their normalized trace differs from that of the corresponding compression by at most $10\tau$ by Cauchy–Schwarz. They retain a fixed absolute trace gap and their normalized Hilbert–Schmidt multiplication error is at most $30\tau$. Transfer them to $V'_{b_1}$ by the unique lifts. Denote the resulting matrices by $\Pi$.

**The second estimate.** On the balls $V'_{r_A s}$, the second centralizer bound gives $f/K^{.116}=o(f_*/W_0)$, and $W_0^2=o(f_*)$. The log volumes are asymptotic to $f_*$ throughout $1\le s\le W_0^6$, and $30\tau\le e^{-100W_0}$. Thus part 1 of [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection) gives a state $\omega$ with $p\|\omega\|\ll1$ and coefficients of modulus at most $2e^{-W_0}$ on the nonidentity left differences of $A$.

The unit vectors $\Pi(x)\omega^{1/2}$ for $x\in A$ span a space of complex dimension at most $p$, by simultaneous diagonality. For $x\ne y$ the inner product has modulus at most

$$
       2e^{-W_0}+30\tau\sqrt{p\|\omega\|}\le3e^{-W_0}.
$$

Indeed apply the error estimate of [retained](../13_moments/1_tests.md#13_moments/1_tests::def::retained) to $\omega^{1/2}$. By [vectors](../9_commuting/1_diagonal.md#9_commuting/1_diagonal::lem::vectors) we obtain

$$
 h(A)\ll(1+p e^{-2W_0})\log(4p)=o(f/K^5).
$$

This uses $\log(4p)=O(K)$ and $\exp(K^{.109}-2K^{.110})=o(K^{-6})$. It contradicts the lower bound for $h(A)$. $\blacksquare$
