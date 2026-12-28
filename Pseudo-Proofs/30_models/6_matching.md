---
namespace: 30_models/6_matching
imports:
  - 5_normal.md
  - ../29_support/2_models.md
---

# Matching and a uniform conjugation estimate

We strengthen the constant bound for commuting normal subgroups to one. The key point is that translation gives a consistent permutation of a maximizing family, even when the subgroups of that family need only be normal in a proper subgroup.

---

<a id="30_models/6_matching::lem::one"></a>`lem::one` << [30_models/5_normal::def::local](5_normal.md#30_models/5_normal::def::local)

**Lemma (No two commuting normal subgroups).**
If $l\ge K^{20}$ and $l e(.357)\le M\le e(.40)$, then

$$
                  \mu(l,M,F\exp(-K^{.38}))=1.
$$

**Proof.**

**Choosing an interval.**
Assume the maximum is at least two with $\epsilon=F\exp(-K^{.38})$. Given the current $l,M,\epsilon$ put $a=l(M/l)^{1/3}$, $c=l(M/l)^{2/3}$ and consider three new triples

$$
       (10l,a/K^8,4\epsilon),\qquad (10a,c/K^8,4\epsilon),
                              \qquad (10c,M/4,4\epsilon).
$$

The maximum cannot decrease in any of them. Move to one with strict increase if possible. By [number](5_normal.md#30_models/5_normal::lem::number) there are at most $O_\gamma(1)$ moves. All proposed triples stay in range for any fixed number of moves, since each new log ratio is at least a third of the old one minus $O(\log K)$ and the original log ratio is at least $K^{.357}$. We reach an interval with all three maxima equal to the current one, say $m\ge2$. Use $l,M,\epsilon,a,c$ for this last step and fix an attaining family $P_1,\ldots,P_m\triangleleft H$.

**Matching two translates.**
For $s,t\in\mathcal V_{K^5}$ join $i$ on the left to $j$ on the right when $P_i^s\cap P_j^t$ contains a nonidentity element of length at most $a$. Also consider the enlarged edge set using length $c$. There are at most $m$ enlarged edges. Indeed $J=H^s\cap H^t$ satisfies $b(J,M/4)\le2\epsilon$, and the intersections are normal in $J$ and commute across edges since at least one end differs. Use the third triple, with repetitions excluded by [radical](5_normal.md#30_models/5_normal::lem::radical).

Suppose $i$ has no edge at length $a$. By [intersect](5_normal.md#30_models/5_normal::lem::intersect), take nonidentity $u\in P_i^s\cap J$, $v_j\in P_j^t\cap J$ for all $j$, of length at most $6l$. Indeed the translated initial witnesses have length at most $2l$, and adding the other translated group costs at most $2\epsilon$ in that lemma. Put $Z=J\cap\mathcal V_{a/K^4}$ and $J'=\langle Z\rangle$. Taking left differences gives $b(J',a/K^8)\le2\epsilon$. All witnesses belong to $Z$. For every $g\in Z^\ell$,

$$
              [u,v_j^g]\in P_i^s\cap P_j^t,\qquad
              |[u,v_j^g]|_{\mathcal S}\le24l+4\ell a/K^4<a .
$$

Thus all these commutators vanish. By [tests](../29_support/2_models.md#29_support/2_models::lem::tests) $u$ centralizes $v_j^{J'}$. Their normal closures in $J'$ therefore commute and the $v_j$ closures commute with one another. This gives $m+1$ members for the first triple, impossible. The same reasoning works with left and right interchanged. The two edge sets consequently coincide and give a unique matching $\pi_{s,t}$ from left to right.

**Consistency.**
For all indicated translates within the radius $K^5$ we have

$$
     \pi_{s,s}=1,\qquad \pi_{vs,vt}=\pi_{s,t},\qquad
                         \pi_{t,u}\pi_{s,t}=\pi_{s,u}.
$$

The first follows from the initial witnesses. For the second, conjugate a witness of length at most $a$ by $v$. This adds at most $4K^5$ and hence gives an enlarged edge.

For the third let $j=\pi_{s,t}(i)$, $h=\pi_{t,u}(j)$ and suppose $P_i^s\cap P_h^u$ has no nonidentity element of length at most $c$. Put $J=H^s\cap H^t\cap H^u$, $Z=J\cap\mathcal V_{c/K^4}$ and $J'=\langle Z\rangle$.

For each matched pair $i',j'$ between $s,t$, take a nonidentity $w_{i'}\in P_{i'}^s\cap P_{j'}^t\cap J$ of length at most $3a$. Use [intersect](5_normal.md#30_models/5_normal::lem::intersect) on the normal intersection in $H^s\cap H^t$, adding $H^u$. Likewise take $w\ne1$ of length at most $3a$ in $P_j^t\cap P_h^u\cap J$. All these belong to $Z$.

The normal closure of $w$ in $J'$ commutes with that of every $w_{i'}$ with $i'\ne i$, by $j'\ne j$. Also $[w_i,w^g]\in P_i^s\cap P_h^u$ for $g\in Z^\ell$, of length at most $12a+4\ell c/K^4<c$. Thus the two remaining closures commute by [tests](../29_support/2_models.md#29_support/2_models::lem::tests). The $w_{i'}$ closures commute across indices by the $s$ side. This contradicts the second triple since $b(J',c/K^8)\le3\epsilon$.

**Bounded index.**
Set $\rho(s)=\pi_{s,1}$. For $s,t,st\in\mathcal V_{K^5}$ consistency gives $\rho(st)=\rho(s)\rho(t)$. Choose in $\langle\rho(\mathcal S)\rangle$ for each permutation $p$ a representative word $t_p$ of length at most $m!$ whose letters have $\rho$-product $p$, with $t_1=1$. Let $E_0$ consist of the identity and all $t_{\rho(y)p}^{-1} y t_p$ with their inverses, $y\in\mathcal S$. Then

$$
      [D_0:\langle E_0\rangle]\le m!,\qquad
                  \rho(E_0^\ell)=\{1\}.
$$

Indeed left multiplication by letters preserves the union of the cosets $t_p\langle E_0\rangle$, which therefore covers $D_0$. All the requisite products use words of length at most $(2m!+1)\ell<K^5$, giving the second assertion by local multiplication.

**Producing an edge across indices.**
Start with $B=P_2\cap\mathcal V_{3l}$. Intersect it with $H^{s^{-1}}$ for $s\in E_0^\ell$ whenever this strictly increases its centralizer on $\mathcal V_{X^5}$. Reading the sets in reverse gives fewer than $\ell$ operations by [tests](../29_support/2_models.md#29_support/2_models::lem::tests). The final $B$ still contains a nonidentity element by [intersect](5_normal.md#30_models/5_normal::lem::intersect), since the coset cost is at most $(1+2\ell)\epsilon$ at the required radii. The family

$$
                        \bigcup_{s\in E_0^\ell}(B\cap H^{s^{-1}})^s
$$

has trivial common centralizer on $\mathcal V_{3l}$. Indeed, for such a centralizing $z$ each $z^{s^{-1}}$ centralizes $B\cap H^{s^{-1}}$, hence $B$ by the stopping rule. Thus $z$ centralizes $B^{E_0^\ell}$. Apply [tests](../29_support/2_models.md#29_support/2_models::lem::tests) with $Z=E_0$ and use [local](5_normal.md#30_models/5_normal::def::local) for the bounded index just obtained.

Retain at most $\ell$ tests with this property and let $s_j$ be their translates. By [intersect](5_normal.md#30_models/5_normal::lem::intersect) there is $1\ne x\in P_1\cap\bigcap_j H^{s_j}\cap\mathcal V_{3l}$. Some retained $y^s$ fails to commute with it, where $y\in B\cap H^{s^{-1}}$. Since $y^s\in H$ and $x\in H^s$ we have

$$
       1\ne[x,y^s]\in P_1\cap P_2^s,\qquad
                  |[x,y^s]|_{\mathcal S}\le12l+4K^5<a.
$$

This forces $\rho(s)(2)=1$, contradicting $\rho(E_0^\ell)=\{1\}$. $\blacksquare$

---

<a id="30_models/6_matching::lem::long"></a>`lem::long` << [30_models/5_normal::def::local](5_normal.md#30_models/5_normal::def::local)

**Lemma (Centralizers even at long tests).**
Suppose $b(H_*,e(.39))\le F\exp(-K^{.395})$ and $P\triangleleft H_*$ has a nonidentity element of $\mathcal V_{K^{20}}$. Then $C_{D_0}(P)\cap\mathcal V_{X^2}=\{1\}$.

**Proof.**
If $1\ne y$ belongs to this intersection, choose at most $\ell$ tests $y^{s_j}$, $s_j\in\mathcal S^\ell$, whose common centralizer on $\mathcal V_X$ is trivial by [tests](../29_support/2_models.md#29_support/2_models::lem::tests). Put $J=\bigcap_j H_*^{s_j}$ and $D_j=P^{s_j}\cap J$. Each is normal in $J$, with a nonidentity element of length at most $6K^{20}$ by [intersect](5_normal.md#30_models/5_normal::lem::intersect), translating the initial witness and adding all other groups. Also $b(J,e(.38))\le\ell F\exp(-K^{.395})\le F\exp(-K^{.38})$.

For normal subgroups $D,D'$ of $J$ containing nonidentity witnesses $u,v$ of length at most $l$, $K^{20}\le l\le e(.37)$, take $M=l e(.357)$, $Z=J\cap\mathcal V_{3M}$ and $J'=\langle Z\rangle$. We have $b(J',M)\le b(J,M)\le F\exp(-K^{.38})$ since $M\le e(.38)$.

Some $g\in Z^\ell$ gives $[u,v^g]\ne1$. Otherwise their normal closures in $J'$ commute by [tests](../29_support/2_models.md#29_support/2_models::lem::tests), contradicting [one](#30_models/6_matching::lem::one) and [radical](5_normal.md#30_models/5_normal::lem::radical). The commutator belongs to $D\cap D'$ and has length at most $4l+12\ell M\le l e(.359)$.

Intersect all $D_j$ by a balanced binary tree, carrying a lone subgroup unchanged. The bound $6K^{20} e(.359)^{\lceil\log_2\ell\rceil}<e(.37)$ verifies each use of the previous step. The final nonidentity witness belongs to $\mathcal V_X$ and centralizes every $y^{s_j}$, a contradiction. $\blacksquare$

---

<a id="30_models/6_matching::prop::conjugation"></a>`prop::conjugation` << [30_models/5_normal::def::local](5_normal.md#30_models/5_normal::def::local)

**Proposition (Conjugation with a uniform exceptional probability).**
Assume in addition that $h(\mathcal V_{e(.47)})\le F e(.15)$. There is an integer $1\le r_0\le e(.46)$ independent of the inputs such that for all $1\ne x\in\mathcal S$ and $1\ne z\in\mathcal V_X$,

$$
      \Pr_{g\ \mathrm{uniform\ on}\ \mathcal V_{r_0}}([x,z^g]=1)
                             <\exp(-F\exp(-K^{.42})).
$$

**Proof.**
Take integers $q\in[e(.40),e(.415)]$, $r_0\in[e(.43),e(.46)]$ with

$$
 \begin{aligned}
 h(\mathcal V_{q+e(.39)})-h(\mathcal V_q)&\le F\exp(-K^{.41}),\\
 h(\mathcal V_{r_0+q})-h(\mathcal V_{r_0})&\le F\exp(-K^{.43}).
 \end{aligned}
$$

Use disjoint intervals of lengths $e(.39)$ and then $q$. Their counts have logarithms $(1-o(1))K^{.415}$ and $(1-o(1))K^{.46}$, respectively, while each total increment is at most $F e(.15)$.

Suppose $A=\{g\in\mathcal V_{r_0}:[x,z^g]=1\}$ satisfies $h(A)\ge h(\mathcal V_{r_0})-F\exp(-K^{.42})$. Put $p(y)=\Pr_{g\ \mathrm{uniform\ on}\ A}([y,z^g]=1)$. We need simultaneous approximations for all $y\in\mathcal V_{X^3}$ by their frequencies in tuples from $A$.

Take $m_0=\lceil K^{12}\rceil$, $\eta=K^{-4}$. At least half of the $m_0$-tuples approximate every $p(y)$ within $\eta$. To prove this, take two independent samples of size $m_0$. If the first is bad, fix a failing $y$ depending on the first sample. Conditional on it, with probability at least $1-1/(m_0\eta^2)>1/2$ the second frequency for this $y$ is within $\eta/2$ by the variance bound. Thus the failure probability is at most twice the probability that some pair of frequencies differs by more than $\eta/2$.

Swap each pair of entries in the same position independently with probability $1/2$, preserving the law. Conditional on the original samples there are at most $(2m_0+1)^\ell$ possible patterns of successful positions across all $y$. Indeed, among the tests $z^g$ commuting with $y$ retain at most $\ell$ with the same common centralizer on $\mathcal V_{X^3}$ by [tests](../29_support/2_models.md#29_support/2_models::lem::tests). The whole pattern is recovered as those tests commuting with every point of this centralizer, which contains $y$.

For a fixed pattern the difference times $m_0$ is a sum of independent random signs with coefficients of magnitude at most one. Its exponential moment at $t$ is at most $\exp(m_0t^2/2)$ by $\cosh t\le\exp(t^2/2)$. Taking $t=\pm\eta/2$ and summing over patterns bounds the original failure probability by

$$
                 4(2m_0+1)^\ell\exp(-m_0\eta^2/8)=o(1).
$$

For $v\in\mathcal V_q$ and good tuples $\mathbf a$, map $(v,\mathbf a)$ to $v^{-1}\mathbf a$ by componentwise left multiplication. Take an image $\mathbf t$ with largest fiber and write $U$ for the possible $v$ in that fiber. Then

$$
 \begin{aligned}
 h(U)&\ge h(\mathcal V_q)-\log2-m_0\big(h(\mathcal V_{r_0+q})-h(A)\big)\\
     &\ge h(\mathcal V_q)-F\exp(-K^{.405}).
 \end{aligned}
$$

Put $W=UU^{-1}$, $H_*=\langle W\rangle$. Since $U\subseteq H_*u_0$ for any $u_0\in U$, distinct left cosets $sH_*$ give disjoint translates $sU$. Thus

$$
             b(H_*,e(.39))\le h(\mathcal V_{q+e(.39)})-h(U)
                                         \le F\exp(-K^{.395}).
$$

For $w=vu^{-1}\in W$, the frequency for $y$ on $u\mathbf t$ equals that for $y^w$ on $v\mathbf t$. Hence $|p(y)-p(y^w)|\le2\eta$ whenever both inputs belong to $\mathcal V_{X^3}$. Starting with $p(x)=1$ gives $p(x^w)\ge1-2\ell\eta$ for $w\in W^\ell$.

Keep at most $\ell$ of these conjugates with the same centralizer in $\mathcal V_{X^3}$. Since $2\ell^2\eta=o(1)$ by the formula for $\ell$, some $g\in A$ gives $z^g$ commuting with all $x^{W^\ell}$. By [tests](../29_support/2_models.md#29_support/2_models::lem::tests) it centralizes $\langle x^{H_*}\rangle$.

Now $P=H_*\cap\langle x^{H_*}\rangle$ is normal in $H_*$. Take $J=H_*\cap H_*^{x^{-1}}$, so $b(J,K^3)\le F/(2\ell)$ using $x\in\mathcal S$. By [intersect](5_normal.md#30_models/5_normal::lem::intersect) some $u\in J\cap\mathcal V_{2K^3}$ has $1\ne[u,x]\in P\cap\mathcal V_{K^{20}}$. Yet $z^g\ne1$ centralizes $P$ and has length at most $X+2r_0<X^2$, contradicting [long](#30_models/6_matching::lem::long). $\blacksquare$
