---
namespace: 6_diameter/5_diameter
imports:
  - ../1_foundations/1_notation.md
  - ../5_caps/5_obstruction.md
  - 1_record.md
  - 2_extremum.md
  - 4_centralizers.md
---

# A quasipolynomial bound in the logarithm of the group order

The first application of the [local obstruction](../5_caps/5_obstruction.md#5_caps/5_obstruction::thm::local_obstruction) needs a saving of order $\log\log X$ in the logarithmic centralizer bound. It gives the hypothesis of the [stronger count](4_centralizers.md#6_diameter/4_centralizers::lem::second). This permits a second application with $W$ of order $\log X$.

---

<a id="6_diameter/5_diameter::lem::improve"></a>`lem::improve` << [6_diameter/2_extremum::as::extremal](2_extremum.md#6_diameter/2_extremum::as::extremal), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Lemma (First use of the local obstruction).**
For the short model of [models](2_extremum.md#6_diameter/2_extremum::lem::models),

$$
                         T(V_{Q^{10}})\le (\log X)^{-12}.
$$

**Proof.**
Consider radii $b_i=Q^{10}(\log X)^{6i}$ up to $Q^{11}$. There are $\lfloor u/(6\log\log X)\rfloor$ successive intervals. By [choice](2_extremum.md#6_diameter/2_extremum::lem::choice) the total ratio of log volumes is at most $(\log X)^{11/10^5}$. Some interval with left endpoint $b$ therefore satisfies

$$
       H=\log|V_b|\ge h,\qquad
       \log |V_{(\log X)^6 b}|\le H\exp\big(O((\log\log X)^2/u)\big)=H+o(H).
$$

Use the balls $V_{bs}$ in [local_obstruction](../5_caps/5_obstruction.md#5_caps/5_obstruction::thm::local_obstruction) with $W=1+12\log\log X$. We have $W\log X=o(H)$ by the model bounds. On $V_{(\log X)^6 b}$ the error is at most $Q^{-9}\le X^{-600}$ and the log centralizer sizes are $o(h/\log\log X)=o(H/W)$ by [first](4_centralizers.md#6_diameter/4_centralizers::lem::first). That lemma also gives $T(V_{2b})\le1-c$ for an absolute $c>0$. The obstruction forces

$$
                T(V_{Q^{10}})\le T(V_{2b})<e^{1-W}=(\log X)^{-12}.
$$

The first inequality is monotonicity of the minimum of the maxima. $\blacksquare$

---

<a id="6_diameter/5_diameter::lem::floor"></a>`lem::floor` << [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Lemma (A second moment).**
Suppose a local model of dimension $d$ and error $\epsilon$ is defined on $A\cup A^{-1}A$ and its inverses, for a nonempty finite set $A$. Then

$$
             d^{-2}\le |A|^{-1}+(T(A^{-1}A)+\epsilon)^2 .
$$

**Proof.**
Take a minimizing state $\rho$. The matrices $\pi(x)\sqrt\rho$, $x\in A$, are unit vectors in complex dimension $d^2$. The average of their rank-one projections has trace one, so the trace of its square is at least $1/d^2$. This is the average squared absolute inner product of two independent uniform samples. Identical indices contribute $1/|A|$. Otherwise local multiplication bounds the absolute inner product by $T(A^{-1}A)+\epsilon$. $\blacksquare$

---

<a id="6_diameter/5_diameter::thm::diameter"></a>`thm::diameter` << [6_diameter/1_record::as::alternating](1_record.md#6_diameter/1_record::as::alternating), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Theorem (Diameter of finite simple groups).**
Assume the polynomial diameter bound for alternating groups. For every nonabelian finite simple group $G$ and every generating set $S$, with $X=\lceil\log|G|\rceil$,

$$
                 \boxed{\displaystyle \Delta(G,S)\le X^{O(\log X)}.}
$$

The implied constant is independent of $G$ and $S$.

**Proof.**
Failure of the conclusion gives unbounded records<sup>[record](1_record.md#6_diameter/1_record::as::record)</sup>. Choose the minimal group $P$ and its extremal generating set by [choice](2_extremum.md#6_diameter/2_extremum::lem::choice). Use the two local models<sup>[models](2_extremum.md#6_diameter/2_extremum::lem::models)</sup>. All remaining coefficients refer to the short model.

Apply [floor](#6_diameter/5_diameter::lem::floor) with $A=V_1$, using [improve](#6_diameter/5_diameter::lem::improve) and $V_1^{-1}V_1\subseteq V_2$. This gives

$$
        d^{-2}\le e^{-h}+((\log X)^{-12}+Q^{-9})^2,\qquad
                        h\gg d\gg (\log X)^{12}.
$$

Here $d\ll h$ and $(\log X)\log\log X=o(h)$ already hold by the model bounds. Now [second](4_centralizers.md#6_diameter/4_centralizers::lem::second) implies

$$
          \max_{1\ne x\in V_{(\log X)^6}}\log|C_P(x)\cap V_{(\log X)^6}|
                  \ll h/(\log X)^6 + (\log X)^6(1+d (\log X)^{-24})\ll h/(\log X)^6 .
$$

Apply [local_obstruction](../5_caps/5_obstruction.md#5_caps/5_obstruction::thm::local_obstruction) again, this time to $V_s$ itself with $W=1+4\log X$. We have $W\log X=o(h)$, the last centralizer estimate is $o(h/W)$, and the extremal growth bound gives

$$
             \log |V_{(\log X)^6}|\le h\exp\big(6(\log\log X)^2/(10^5u)\big)
                                    =h+o(h).
$$

The state gap $T(V_2)\le1-c$ follows from [first](4_centralizers.md#6_diameter/4_centralizers::lem::first). The obstruction would force $T(V_2)<X^{-4}$. But [floor](#6_diameter/5_diameter::lem::floor) also gives

$$
            T(V_2)\ge\sqrt{d^{-2}-e^{-h}}-Q^{-9}
                         \ge \frac{1}{2d}> X^{-4}
$$

for large $X$, since $d\le X^3$. This contradiction bounds the records, completing the proof. $\blacksquare$
