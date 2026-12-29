---
namespace: 23_soluble/1_activity
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/2_blocks.md
  - ../7_local/2_trace.md
  - ../7_local/3_chains.md
  - ../8_soluble/1_extraction.md
  - ../8_soluble/2_short.md
  - ../8_soluble/3_commuting.md
  - ../17_extraction/1_commuting.md
  - ../18_compression/1_compression.md
  - ../18_compression/2_marks.md
  - ../19_caps/1_windows.md
  - ../19_caps/2_stability.md
---

# Obtaining the active commuting set

---

<a id="23_soluble/1_activity::as::ordinary"></a>`as::ordinary` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [19_caps/1_windows::def::windows](../19_caps/1_windows.md#19_caps/1_windows::def::windows), [18_compression/1_compression::def::local](../18_compression/1_compression.md#18_compression/1_compression::def::local)

**Assumption (Two models for one effective block).**
Let $K=\log X\to\infty$ with $X$ an integer, and take increasing balls $V_r$ in a finite group $T$ with $\log|T|\le X$. Write $h(A)=\log|A|$ and $\partial A=A^{-1}A$. Suppose

$$
       K^{.52}\le \log F\le K,\qquad h(V_{e(.47)})\le2F .
$$

On $V_{X^{10000}}$ let the long local unitary model $\pi_+$ have operator error at most $X^{-1000}$, fixed trace gap $0<\gamma_+\le1/10$, and dimension $d_+\le X^3$ with $\log(2+d_+/F)\le K^{.506}$. On $V_{e(.471)}$ take an exact local action $U$ and a projection $P$ of rank $1\le p_0\le F\exp(K^{.11})$ with

$$
      c_P(U_g)\le e^{-K^{.513}},\qquad
      d_P(U_g)\ge\sqrt{2\gamma_0}\quad(g\ne1)
$$

for fixed $0<\gamma_0\le1/10$, with the first bound throughout the domain.

---

<a id="23_soluble/1_activity::lem::commuting"></a>`lem::commuting` << [as::ordinary](#23_soluble/1_activity::as::ordinary)

**Lemma (A commuting set in short range).**
If $Y\subseteq V_1$ generates a soluble group and $h(Y)\ge F/K^{.12}$, there is a pairwise commuting $B_0\subseteq V_{e(.38)}$ with $h(B_0)\ge b_0=F/K^{.344}$.

**Proof.**
Enlarge $Y$ by inverses and $1$ if necessary. Apply [cover](../17_extraction/1_commuting.md#17_extraction/1_commuting::thm::cover) to its generated soluble group with $U$ there the whole group, letters $Y$ and $W=K^{.51}$. The logarithmic cost of the coset record is

$$
    O_{\gamma_+}\big(d_+ e^{-W}(1+W)^2+e^{3W}(1+W)^3\big)=o(F/K^{10}).
$$

For a largest class $Y'$ put $S=\partial Y'$ and $H=\langle S\rangle$. Then $h(S)\ge h(Y)-o(F/K^{10})$ and

$$
          \operatorname{dl}H=O_{\gamma_+}(K^{.34}\log^{1/3}(2K)+\log(2K))
                \le K^{.35}
$$

for large $K$. Apply [short_tests](../8_soluble/2_short.md#8_soluble/2_short::lem::short_tests) with $s=1$, $k=K$ in [sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::as::sample), using $Y$ and $\pi_+$. Indeed $h(Y)\ge K^5$ and $\log(K^4(2+d_+/h(Y)))=o(K)$. We obtain $D\triangleleft H$ and tests $\mathcal T\subseteq D\cap S^u$, $u\le e(.355)$, with

$$
  D'\le A=Z(D),\qquad C_H(\mathcal T)\cap S^{\lfloor X^3\rfloor}
       = C_H(D)\cap S^{\lfloor X^3\rfloor},\qquad
        C_H(D)\cap S^8\text{ pairwise commuting}.
$$

Reduce $\mathcal T$ to $O_{\gamma_+}(K)$ tests. Choose one new member whenever it strictly decreases the common centralizer on $S^{\lfloor X^3\rfloor}$. The same witness gives a strict decrease on $V_{2X^3}$, so [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) rules out more than $256\gamma_+^{-2}\log d_+$ steps, using the first integer number of steps exceeding this bound. For empty tests take $B_0=S$.

If $h(A\cap S^{e(.36)})\ge b_0$, use this set as $B_0$. Henceforth suppose this log size is smaller. Put

$$
       A_*=A\cap S^{100(u+1)},\qquad R_*=\lceil\exp(2K^{.11})\rceil .
$$

**Centralizing the short center.**
Use [freeze](../18_compression/2_marks.md#18_compression/2_marks::lem::freeze) with letters $S$, the group $A$ normalized by $H$, and $D,Y$ there equal to $A_*,S$. The set $A_*$ and the required commutators belong to $A\cap S^{e(.36)}$. Thus $b=2b_0+1$ is allowed, $\log(2+p_0/b)=O(K^{.11})<K^{.115}$, and $\gamma=\sqrt{2\gamma_0}$ suffices. The entire domain needed has radius at most $1000(200(u+1)+2e(.47))\le e(.471)$. This gives $Y_1\subseteq S$ with

$$
       [Y_1 Y_1^{-1},A_*]=1,\qquad
             h(Y_1)\ge h(S)-O_{\gamma_0}(b_0 K^{.11}).
$$

For the short model use [joint](../18_compression/1_compression.md#18_compression/1_compression::lem::joint) with $\tau=e^{-K^{.30}}$, $D$ there equal to $A_*$, and all elements of $S^{e(.36)}$ centralizing $A_*$ as the preserving family. Their matrix commutations hold exactly since the two-letter products lie in the domain. The numerical hypothesis follows from $\log p_0=O(K)$.

Write $M(g)$ for the resulting unitaries on $P$, $E$ for its blocks with dimensions $n_E$, and $\mu_E=n_E/p_0$. The restriction $M_E(v)$ is a scalar $\lambda_E(v)I_E$ on $A_*$. Products of at most ten letters of $S^{e(.36)}$ evaluate within $100\tau\sqrt{p_0}$ of the corresponding true products on $P$, since all prefixes are in the domain.

Call blocks with $n_E\le R_*$ small. Define

$$
 d_s(v,w)^2=\sum_{E\ {\rm small}}\mu_E|\lambda_E(v)-\lambda_E(w)|^2,
 \qquad J=\{v\in A_*:d_s(v,1)\le\sqrt{\gamma_0}/4\}.
$$

On all blocks combined the distance for distinct $v,w\in A_*$ is at least $\sqrt{2\gamma_0}-20\tau$ by the displacement of $v^{-1}w$. Two distinct members of $J$ have $d_s\le\sqrt{\gamma_0}/2$, hence their phases on some large block differ by at least $\sqrt{\gamma_0}/2$. Recording a circle net of mesh $\sqrt{\gamma_0}/8$ on every large block is injective. Thus $h(J)=O_{\gamma_0}(p_0/R_*)$.

**Using the long model on the remaining differences.**
Apply [trace_blocks](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::trace_blocks) and [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action) at base radius $2$ to $H,D,A$. Write $\sigma$ for the permutation of the long blocks and $\lambda_E^+(v)$ for their phases on $A_*$. Each nonidentity $v\in J$ is detected on a random long block, drawn proportionally to dimension, with probability at least $\gamma_+/4$ at threshold $|\lambda_E^+(v)-1|\ge\sqrt{\gamma_+/2}$. Indeed the expected squared distance is at least $2\gamma_+-O(X^{-75})$ and the maximum is four. Independent sampling and a union bound with $\lceil4(1+h(J))/\gamma_+\rceil$ draws give a set $\mathcal N$ detecting all of them.

On $Y_1$ record $\sigma(y)^{-1}E$ for every $E\in\mathcal N$. Take a largest class and right multiply by the inverse of a fixed member, obtaining $1\in W'\subseteq S^2$. It centralizes $A_*$ and fixes each selected long block by local multiplication. This record, and each subsequent record of log cost $O(K^2)$ per selected long block, cost at most

$$
      O_{\gamma_0,\gamma_+}\big(K^2(1+p_0/R_*)\big)=o(F/K^{10}).
$$

**Two types of commutator records.**
The first type is for $y\in W'$ and uses all entries

$$
              z_y(c,t)=[ycy^{-1},t]\qquad(c,t\in\mathcal T).
$$

The second is for any fixed nonempty $W''\subseteq (W')^{-1}W'$ with $[W'',\mathcal T]\subseteq A$, using $z_w(t)=[w,t]$ for $w\in W''$. All entries and quotients of two corresponding entries belong to $A_*$, by normality and $D'\le A$ in the first case and the hypothesis in the second. Their $S$-lengths are at most $8u+16$. The letters preserve every short block and each selected long block, since $D$ centralizes $A$.

On a selected long block, substitute the restrictions of the block-permuting approximants for the letters, using adjoints for inverses. The resulting commutator is within $O(X^{-75})$ in operator norm of its long scalar, by local multiplication and the approximations. By [single_block](../8_soluble/3_commuting.md#8_soluble/3_commuting::lem::single_block) with $\eta=X^{-70}$ the log number of possible arrays of rounded values is $O(\log^2(2d_+))=O(K^2)$, using part 2 for the first type and part 1 for the second. Equality of these records puts all corresponding long scalars within $O(X^{-70})$.

On a small block $E$, substitute $M_E$ for the letters. For each fixed input $y$ or $w$ call the block good if all resulting commutators are within $\eta=e^{-K^{.26}}$ in operator norm of the respective scalar $\lambda_E(z) I_E$. The total mass of bad small blocks for this input is at most

$$
        (|\mathcal T|+1)^2 R_* (200\tau)^2/\eta^2 \le e^{-K^{.25}}.
$$

Indeed for each entry the full Hilbert–Schmidt error is at most $200\tau\sqrt{p_0}$ by the short product estimate. Failure in one block contributes at least $\eta^2$ to its square, and the weight of that block is at most $R_*/p_0$. For a fixed small block, apply [single_block](../8_soluble/3_commuting.md#8_soluble/3_commuting::lem::single_block) just to the inputs good there, since $\eta R_*^6=o(1)$. The log count of rounded arrays is $O(\log^2(2R_*))$, with one extra symbol for a bad block. In particular the first type only uses commutators with a common $y$ within each array. It needs no joint good-block condition on pairs of inputs.

**Sampling and exact recovery.**
For each type, after fixing its input set draw $m=\lceil C b_0\rceil$ independent short blocks according to $\mu_E$, for a sufficiently large constant $C=C(\gamma_0)$. If $v,w\in A_*$ have $d_s(v,w)>\sqrt{\gamma_0}/8$, then the chance of drawing a small block on which the phase distance exceeds $\sqrt{\gamma_0}/16$ is at least $\gamma_0/1000$, by the squared distance and the bound four.

For every such pair simultaneously, at least $m\gamma_0/2000$ hits occur with probability at least $.99$. Indeed the failure bound per pair from the exponential moment of minus the count is $\exp(-(1/2-e^{-1})m\gamma_0/1000)$, and there are at most $e^{2b_0}$ pairs. The expected fraction of inputs with more than $m\gamma_0/10000$ bad small blocks is $o(1)$ by Markov's inequality. Choose a sample with the simultaneous hits and retain at least half the inputs obeying the bad-block limit.

Store the rounded arrays or bad symbols at the sampled small blocks, with the selected long records. The log cost including the restriction is

$$
       O_{\gamma_0,\gamma_+}\big(1+m\log^2(2R_*)+K^2(1+p_0/R_*)\big)
                        =O_{\gamma_0,\gamma_+}(F/K^{.124}).
$$

For two equal records, corresponding entries $v,w$ must have $d_s(v,w)\le\sqrt{\gamma_0}/8$. Otherwise one of the many hit blocks is good for both, contradicting agreement of the rounded scalars. Since $v^{-1}w\in A_*$, short multiplication now gives $d_s(v^{-1}w,1)\le\sqrt{\gamma_0}/8+200\tau$, so $v^{-1}w\in J$. Its long scalars on $\mathcal N$ are all within $O(X^{-70})$ of one by local multiplication. Detection forces $v=w$.

**Back to the group.**
Take a largest first record class $W_1$ among retained inputs. Fix $v\in W_1$ and put $W''=v^{-1}W_1$. For $y\in W_1$ and $c\in\mathcal T$, the element

$$
                (vcv^{-1})^{-1}ycy^{-1}\in D\cap S^{2u+8}
$$

centralizes $\mathcal T$, by equality of commutators. Thus it centralizes $D$ by the short tests and belongs to $A$. Conjugating by $v^{-1}$ and using normality of $A$ gives $[W'',\mathcal T]\subseteq A$. Take a largest class $W_2$ after the second record, with a fresh sample. Equality of all $[w,t]$ gives

$$
         B_0=\partial W_2\subseteq C_H(\mathcal T)\cap S^8
                      =C_H(D)\cap S^8 .
$$

These elements commute pairwise and $h(B_0)\ge h(Y)-O_{\gamma_0,\gamma_+}(F/K^{.124})\ge b_0$. All choices of $B_0$ lie in $V_{e(.38)}$. $\blacksquare$

---

<a id="23_soluble/1_activity::lem::stabilize"></a>`lem::stabilize` << [19_caps/1_windows::def::detection_data](../19_caps/1_windows.md#19_caps/1_windows::def::detection_data), [19_caps/1_windows::def::activity](../19_caps/1_windows.md#19_caps/1_windows::def::activity)

**Lemma (Stabilizing a commuting set).**
Suppose the short model conditions hold with $f=F$, with the domain and all model estimates extended to $V_{e(.471)}$, and $\log(d/F)\le2K^{.11}$. Suppose $B_0\subseteq V_{e(.38)}$ is pairwise commuting with $h(B_0)\ge F/K^{.344}$ and the model is diagonal on $\{1\}\cup B_0\cup B_0^{-1}\cup\partial B_0$ in one basis. Then some $B^+\subseteq B_0$ gives centralizer activity.

**Proof.**
Use [relative](../19_caps/2_stability.md#19_caps/2_stability::lem::relative) with $U_y=\pi(y)$ for $y\in B_0$ and

$$
         a=F/K^{.459},\quad W_g=2K^{.11},\quad
         n=d,\quad P=e(.20),\quad\epsilon=\sqrt\gamma/10 .
$$

Indeed $\log(2+d/a)\le2W_g$, $\log\log(3+d)=o(W_g)$ and $W_g=o(\log P)$. The restricted set $B^+$ has

$$
      h(B^+)\ge F/K^{.344}-O_\gamma(F/K^{.349})\ge F/(2K^{.344}).
$$

For $z\in V_{e(.47)}$, if some $B'\subseteq B^+$ in a left coset of $C_T(z)$ has $h(B')\ge h(B^+)-a$, then $[z,\partial B']=1$. Hence $\pi(z)$ commutes with each $\pi(x)^*\pi(y)$ for $x,y\in B'$ up to additive error at most $6\varepsilon\sqrt d$, by local multiplication in the two orders. This is at most $P^{-1}\sqrt d$.

The lemma gives error $\epsilon\sqrt d$ for every $x,y\in B^+$. Therefore each group commutator $[z,x^{-1}y]$ has model distance from $I$ at most $(\epsilon+6\varepsilon)\sqrt d<\sqrt{2\gamma d}$, forcing triviality by the trace gap. All prefixes are covered since $2e(.47)+4e(.38)\le e(.471)$. This proves activity. $\blacksquare$

---

<a id="23_soluble/1_activity::prop::ordinary"></a>`prop::ordinary` << [as::ordinary](#23_soluble/1_activity::as::ordinary), [19_caps/1_windows::def::activity](../19_caps/1_windows.md#19_caps/1_windows::def::activity)

**Proposition (Activity from the two models).**
If $Y\subseteq V_1$ generates a soluble group and $h(Y)\ge F/K^{.12}$, the two models give a short model with centralizer activity and $f=F$.

**Proof.**
Take $B_0$ from [commuting](#23_soluble/1_activity::lem::commuting). Apply [joint](../18_compression/1_compression.md#18_compression/1_compression::lem::joint) on $V_{e(.471)}$ to $D=\{1\}\cup B_0\cup B_0^{-1}\cup\partial B_0$, whose matrices commute since pair products are in the domain. Use $\tau=e^{-K^{.469}}$, allowed since $10^6\log(4p_0)e^{-K^{.513}}\le\tau^4$.

Choosing bases on the blocks gives diagonal matrices on $D$, normalized multiplication error $30\tau\le\varepsilon$ and displacement at least $\sqrt{2\gamma_0}-10\tau$ off the identity. This gives trace gap $\gamma_0/2$ for large $K$. If $p_0<F$, take $\lceil F/p_0\rceil$ copies in direct sum, preserving normalized bounds. Thus $F\le d\le e^{2K}$ and $\log(d/F)\le2K^{.11}=o(W)$. The volume condition follows from $4L<e(.47)$. Apply [stabilize](#23_soluble/1_activity::lem::stabilize). $\blacksquare$

---

<a id="23_soluble/1_activity::as::starter"></a>`as::starter` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [19_caps/1_windows::def::windows](../19_caps/1_windows.md#19_caps/1_windows::def::windows)

**Assumption (One model at an intermediate scale).**
Let $K\to\infty$, $M=e(.53)$ and let $T$ be a finite group with increasing balls $V_r$. Suppose

$$
       \tfrac12 K^{.472}\le\log F=O(K^{.525}),\quad
       h(V_{e(.47)})\le2F,\quad h(V_{M^{500}})\le M .
$$

On $V_{M^{500}}$ take a local unitary model of dimension at most $F e(.09)$, operator error at most $M^{-1000}$ and fixed trace gap $0<\gamma_0\le1/10$. Suppose $Y\subseteq V_1$ has $h(Y)\ge F/K^{.12}$ and generates a soluble group of derived length $o(\log M)$.

---

<a id="23_soluble/1_activity::prop::starter"></a>`prop::starter` << [as::starter](#23_soluble/1_activity::as::starter), [19_caps/1_windows::def::activity](../19_caps/1_windows.md#19_caps/1_windows::def::activity)

**Proposition (Activity at the intermediate scale).**
The intermediate model assumptions give a short model with centralizer activity and $f=F$.

**Proof.**
Use [local](../17_extraction/1_commuting.md#17_extraction/1_commuting::lem::local), since the dimension is $M^{o(1)}$, $h(Y)\ge(\log M)^5$ and the parameter $L_*$ there is $O(K^{.09})$. This yields commuting $B_0\subseteq V_{e(.10)}$ with $h(B_0)\gg_{\gamma_0} F/K^{.30}\ge F/K^{.344}$. Use [diagonal_approximation](../4_sections/2_blocks.md#4_sections/2_blocks::lem::diagonal_approximation) on $\{1\}\cup B_0\cup B_0^{-1}\cup\partial B_0$ with $\delta=M^{-1000}$. Replace the model on this set by the diagonal approximants. Choose adjoints on inverse pairs and $I$ at $1$. For involutions replace each diagonal entry by the nearer sign.

Indeed its distance to the spectrum of the true self-adjoint unitary is at most $M^{-340}$ by evaluating the error on that basis vector. Thus all changes cost at most $2M^{-340}$ in operator norm. On $V_{e(.471)}$ the resulting normalized multiplication defect is at most $7M^{-340}<\varepsilon$ and the trace gap is at least $\gamma_0/2$. Take copies in direct sum as necessary to get $F\le d\le e^{2K}$ with $\log(d/F)\le2K^{.11}$. As $K^{.471}\le\log F\le K$ and $4L<e(.47)$, [stabilize](#23_soluble/1_activity::lem::stabilize) applies. $\blacksquare$
