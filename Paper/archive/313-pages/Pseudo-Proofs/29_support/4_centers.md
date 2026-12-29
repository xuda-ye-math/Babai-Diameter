---
namespace: 29_support/4_centers
imports:
  - 1_classes.md
  - 2_models.md
  - 3_blocks.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../4_sections/1_setup.md
  - ../4_sections/6_simple.md
  - ../6_diameter/1_record.md
  - ../6_diameter/2_socle.md
  - ../7_local/3_chains.md
  - ../7_local/4_balls.md
  - ../8_soluble/4_visible.md
  - ../12_coordinates/1_modules.md
  - ../17_extraction/1_commuting.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/8_tower.md
  - ../25_comparison/9_classes.md
---

# Displacement on a short quotient

Fix an active representative $i$. We use the short quotient to count small displacements. A second component of its representation measures displacement within the source itself.

---

<a id="29_support/4_centers::lem::measurement"></a>`lem::measurement` << [29_support/3_blocks::def::cover](3_blocks.md#29_support/3_blocks::def::cover), [29_support/1_classes::def::passing](1_classes.md#29_support/1_classes::def::passing), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Measuring a quotient by a centralizer).**
There is a displacement $d_i$ in a genuine orthogonal representation of $T_i^0$ such that

$$
 \begin{gathered}
 d_i(\rho_i x)\le2d_N(x),\qquad
 d_i(\rho_i x)\le X^{.6}\ \Longrightarrow\
       xM_i\cap B(X^{1.4})\ne\varnothing,\\
 d_N(xyx^{-1})\le d_N(y)+2d_i(\rho_i x)
          \qquad(x\in G^\circ,\ y\in C_{G^\circ}(M_i)).
 \end{gathered}
$$

Writing $\mathcal D(r)=\{z\in T_i^0:d_i(z)\le r\}$, we have

$$
 h(\mathcal D(r_N R^{B_{\rm sup}+1}))\le K^{O(1)} f\exp(K^{.108}),
 \qquad h(\mathcal D(X^{.6}))\le h e^{18L}=fR^{o(1)} .
$$

**Proof.**
Write $U_0,v_0$ for the representation and vector giving $d_N$ on $G^\circ$. Use the square roots of the averaged rank-one operators from [comparison](../25_comparison/8_tower.md#25_comparison/8_tower::lem::comparison), now averaging over $M_i$, with the Gaussian kernel

$$
 \langle\xi_g,\xi_{g'}\rangle=\exp(-d_N(g^{-1}g')^2/X^{1.6})
$$

and weight $X^{.7}$ on the Gaussian component. More explicitly, for a representation and vector $U,z$ use
$A(U,z)=(\mathbb E_{a\in M_i}|U_a z\rangle\langle U_a z|)^{1/2}$.
Take the Hilbert–Schmidt displacement of
$A(U_0,v_0)\oplus X^{.7}A(L,\xi_1)$
under conjugation, with $L_g\xi_1=\xi_g$. The Gaussian Gram matrix is positive by the exponential series and the tensor powers of the Gram matrix of $U_0(g)v_0$. The conjugation action on matrices commuting with $M_i$ factors through $T_i^0$. We may use real Hilbert spaces throughout.

For each component the square-root estimate applied to the columns $|M_i|^{-1/2}U_a z$ and $|M_i|^{-1/2}U_a U_x z$ bounds the displacement by $\sqrt2$ times that at $z$, since $x$ normalizes $M_i$. The Gaussian displacement at $\xi_1$ is at most $\sqrt2 X^{-.8}d_N(x)$, giving the first estimate. If $d_i(\rho_i x)\le X^{.6}$, write $A=A(L,\xi_1)$ and $A'=L_x A L_x^*$. Their Hilbert–Schmidt norms are one and their distance is at most $X^{-.1}$. Hence

$$
 \tfrac14\le |\operatorname{tr}(AA')|^2
 \le |M_i|\operatorname{tr}(A^2(A')^2)
 =|M_i|\mathbb E_{a,b\in M_i}\exp(-2d_N(a^{-1}xb)^2/X^{1.6}).
$$

If all such representatives had displacement above $X^{1.4}$ the right side would be at most $\exp(X-2X^{1.2})$. For the last comparison use $\|(U_0(y)-I)A(U_0,v_0)\|_2=d_N(y)$ by commutation. The same equality holds for $xyx^{-1}$, and moving $x$ across the square root costs at most $2d_i(\rho_i x)$.

We next bound the number of records needed to test membership in $M_i$, using the word $w$ of [pure](3_blocks.md#29_support/3_blocks::lem::pure). On $B(X^{1.8})\cap G^\circ$ common centralizers of tests in this same set give fewer than $\ell_0=K^{O(1)}$ strict drops. Indeed all candidates and tests have representatives in $\Gamma\cap V_{X^{18}}$ by [passing](1_classes.md#29_support/1_classes::def::passing). Test commutation on the radical quotient since the products lie in $B(X^2)$, where that quotient is injective. Apply [quotient](../25_comparison/9_classes.md#25_comparison/9_classes::lem::quotient) with alphabet $\Gamma\cap V_{X^{26}}$, containing $Y$ and admitting the required model on its $Q^{10}$-th power by [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows).

Apply [orbit_tests](../7_local/3_chains.md#7_local/3_chains::lem::orbit_tests) in $G^\circ$ with alphabet $S_0$, initial test $w$, $m=\ell_0$ and $L=\lceil2X\rceil$. The conjugates in $w^{S_0^{\ell_0}}$ have displacement at most $r_N b K^{O(1)}$. Conjugating any candidate of displacement at most $X^{1.5}$ by $S_0^L$ adds only $X^{1+o(1)}$.

Thus tests and conjugated candidates stay in $B(X^{1.8})\cap G^\circ$. By the definition of $M_i$ in [pure](3_blocks.md#29_support/3_blocks::lem::pure), the resulting list $y_j\in w^{S_0^{\ell_0}}$ detects membership in $M_i$ on $B(X^{1.5})\cap G^\circ$.

Choose for each element of $\mathcal D(r)$, $r\le X^{.6}$, a representative $x$ with $d_N(x)\le X^{1.4}$. The values $xy_jx^{-1}$ determine $xM_i$ since the difference of representatives has displacement below $X^{1.5}$. For $r\le r_N R^{B_{\rm sup}+1}$ each value has displacement at most

$$
 r_N b K^{O(1)}+2r\le r_N R^{A_0+2}.
$$

Use [passing](1_classes.md#29_support/1_classes::def::passing) and [cost](1_classes.md#29_support/1_classes::lem::cost) on these records. For the larger ball just lift to $V_{X^{18}}$ and use [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) with $L=o(\log R)$. $\blacksquare$

---

<a id="29_support/4_centers::lem::tiny"></a>`lem::tiny` << [29_support/2_models::def::active](2_models.md#29_support/2_models::def::active), [29_support/1_classes::def::passing](1_classes.md#29_support/1_classes::def::passing), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates)

**Lemma (Very small displacements in the source).**
Fix an integer $C_{\rm tiny}>2C_{\rm soc}+R_0+C_L+400$. Use $U,J$ from [active](2_models.md#29_support/2_models::def::active) with $v_J$ the minimizing unit vector multiplied by $D_J$ and $\lambda$ its action. Suppose

$$
 \|z-v_J\|\le2X R^{1003},\qquad
 1\in Y'=Y'^{-1}\subseteq J^{\lfloor2R^{1/2}\rfloor},
 \qquad \|(\lambda(y)-I)z\|\le4X^{-C_{\rm tiny}+2}
                                    \quad(y\in Y').
$$

For $H=\langle Y'\rangle$, the image of $Y'$ modulo $\operatorname{Rad}H$ has log size $O(E)$.

**Proof.**
Set $Q_s=X^{C_{\rm soc}}$. Each $Y'$ word of length at most $Q_s^2 D X^3$ has displacement at $v_J$ at most

$$
 4X R^{1003}+4X^{2C_{\rm soc}}D X^{5-C_{\rm tiny}}
       \le s=D_J X^{-C_L-301},
$$

by [source](2_models.md#29_support/2_models::lem::source) and [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size). By [large_window](../7_local/4_balls.md#7_local/4_balls::lem::large_window) there is a model on the source displacement ball of radius $sX^{300}$ as required by [local_data](../4_sections/1_setup.md#4_sections/1_setup::as::local_data), with fixed trace gap. Here $\log |U|\le Z_b$, and $s\to\infty$.

Use the socle coordinates of $H/\operatorname{Rad}H$ at $Q_s$. Record the visible small action at cost $O(K^3)$ as in [classes](1_classes.md#29_support/1_classes::lem::classes), using [visible](../6_diameter/2_socle.md#6_diameter/2_socle::lem::visible) and [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size) on this model. For each large coordinate $U'$ with inner alphabet $J'$ satisfying

$$
 \frac{h(J')}{\log |U'|}<\frac{h e^{-L}}{\log|P|},
$$

record its destination and isomorphism modulo inner automorphisms, then its inner action relative to a fixed word with these data. This costs $O(K)+h(J')$ per source by [Kohl](../references.md#references::ref::Kohl), since pairwise differences have length at most $2<Q_s$. The sum is $O(h e^{-L})$, using $h(J')\ge K$ by [coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates) and $\sum\log |U'|\le\log |P|$.

If two letters agree in all these records but differ in the radical quotient, their left difference has a nontrivial commutator there with some socle generator from [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base). Its support omits the recorded sources. Its length is at most $4+2Q_s^{1/10}<Q_s^{1/4}$, so it must have nonempty large support by visibility. On every large factor of this support the alphabet $J'$ gives diameter at most $D X^3$. Indeed [central_dimension](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::central_dimension) at the identity gives dimension at most that of $U$, itself at most $n$. The density comparison in [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) gives $D_{J'}\le DX$, and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) gives the claimed diameter.

The small factors satisfy this bound by [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small). Now [isolate](../6_diameter/2_socle.md#6_diameter/2_socle::lem::isolate) gives full lifts of one large factor in the displacement ball of radius $s$ over a soluble kernel, contradicting [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section). Thus the records suffice. $\blacksquare$

---

<a id="29_support/4_centers::prop::center"></a>`prop::center` << [29_support/3_blocks::def::cover](3_blocks.md#29_support/3_blocks::def::cover), [29_support/2_models::def::active](2_models.md#29_support/2_models::def::active), [29_support/1_classes::def::passing](1_classes.md#29_support/1_classes::def::passing), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Proposition (A true center for the short quotient).**
For each active representative, $T_i^0$ admits an orthogonal representation $U'$ with a vector $v$ displaced at most one by $S_T$. Write $\ell_z(x)=\|(U'_x-I)z\|$. For $C_{\rm tiny}$ as in [tiny](#29_support/4_centers::lem::tiny) set

$$
 m=\left\lceil C_{\rm tiny} K/\log R\right\rceil,\qquad
 M=2m\lceil\log R\rceil,\qquad c=1+1/(2M),\qquad \sigma=R^{1000}/\sqrt f .
$$

Then

$$
 \begin{gathered}
 H_*=\log\sum_{x\in T_i^0}\exp\big(-\ell_v(x)^2/(128c^2 M^2\sigma^2)\big)
                         \le K^{O(1)}f\exp(K^{.108}),\\
 h(S_T^{R^{40}})\le fR .
 \end{gathered}
$$

For every $\|z-v\|\le R^{1003}$ the $\psi_i$ image of

$$
 \{x\in S_T^{\lfloor R^{1/2}\rfloor}:\ell_z(x)\le X^{-C_{\rm tiny}+1}\}
$$

lies in at most $\exp(f e^{-K^{.49}})$ left cosets of one soluble subgroup of $L_i$ of derived length at most $\lceil K^{.35}\rceil$.

**Proof.**
Use the vector for $d_i$ in [measurement](#29_support/4_centers::lem::measurement), divided by $4r_N e(.51)$. Its displacement on every letter is at most $1/2$. Add, in direct sum, the following genuine representation of $L_i$ pulled back by $\psi_i$. For each coset $a$ of $F_i$ use one copy of the source representation space. Send that copy to the $ga$ copy by

$$
            \lambda(\chi(s_{ga}^{-1}g s_a)).
$$

Inserting the intermediate representative proves multiplicativity. Put $v_J/(2X)$ in each copy. By [source](2_models.md#29_support/2_models::lem::source) the displacement of an $\Omega_i$ letter is at most $\sqrt q/(2X)<1/2$ in the sum, proving the letter bound.

In the sum for $H_*$ the terms with $d_i\le r_N R^{B_{\rm sup}+1}$ cost at most the volume of this ball. For larger $d_i$ up to $X^{.6}$ the negative exponent has magnitude at least $fR^{100}$, since $B_{\rm sup}\ge1101$, $e(.51)=R^{o(1)}$ and $M=O(K)$. This dominates the log volume $fR^{o(1)}$ from [measurement](#29_support/4_centers::lem::measurement). For $d_i>X^{.6}$ it is at least $fX^{1.2-o(1)}>2X$, greater than twice the log group order. This proves the first bound. For the second, $S_0^{R^{40}}$ lies in $B(r_N e(.51)R^{40})$ and [passing](1_classes.md#29_support/1_classes::def::passing) suffices.

Consider the indicated small-displacement set. Divide its images in $L_i$ by the left cosets of $F_i$, at log cost $O(K)$. Take all left differences within each class, and let $Y'$ be their combined $\chi$ image. Every such difference has length at most $2R^{1/2}$ in $\Omega_i$, so the source word has at most that length in $J$ by telescoping the transitions in [source](2_models.md#29_support/2_models::lem::source).

Use the block belonging to $F_i$, for which $s_{F_i}=1$. The component of $z$ there, multiplied by $2X$, differs from $v_J$ by at most $2XR^{1003}$. The displacement of each source difference at this vector is at most $4X^{-C_{\rm tiny}+2}$ by subadditivity. Thus [tiny](#29_support/4_centers::lem::tiny) applies.

Use [cover](../17_extraction/1_commuting.md#17_extraction/1_commuting::thm::cover) on $H=\langle Y'\rangle$ with normal subgroup $\operatorname{Rad}H$ and $W=K^{.51}$. Its required model is furnished by [large_window](../7_local/4_balls.md#7_local/4_balls::lem::large_window) on the $J$-word ball of radius $X^{9000}$, since $2R^{1/2}X^{8500}<X^{9000}$. Its dimension $d$ has $\log(2+d/f)=O(L)$ by the displacement volume comparison in [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) with $D_J\ge D X^{-R_0-2}$. There is a common subgroup of derived length at most $\lceil K^{.35}\rceil$, using $W^{2/3}\log^{1/3}(2+W)+\log(2K)=o(K^{.35})$.

Refine each original class by the left coset of this subgroup occupied by the source difference from a fixed representative. Including the cost of the radical image, the logarithm of the number of classes is at most

$$
 O\big(K+E+d e^{-W}(1+W)^2+e^{7W}(1+W)^3\big)
                         \le f e^{-K^{.49}}
$$

by [cost](1_classes.md#29_support/1_classes::lem::cost). Rounding $e^W$ up in the covering estimate changes only an absolute factor.

Take in $L_i$ the group generated by all differences within the refined classes. It lies in $F_i$ and maps by $\chi$ into the common soluble subgroup. Its derived group at depth $\lceil K^{.35}\rceil$ has generators of $\Omega_i$-length at most $O(X4^{\lceil K^{.35}\rceil}R^{1/2})<X^3$ by [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words). Each acts trivially at the source, hence is trivial by [classes](1_classes.md#29_support/1_classes::lem::classes). The refined classes therefore give the required cover in $L_i$. $\blacksquare$
