---
namespace: 7_local/3_chains
imports:
  - 2_trace.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../4_sections/1_setup.md
---

# Short centralizer chains

The arguments in this module apply to arbitrary finite groups and increasing balls<sup>[balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)</sup>. The balls need not generate the group. We first bound the depth of an adaptive sequence of binary tests. We then encode witnesses to strict centralizer inclusions by vectors in a matrix space.

---

<a id="7_local/3_chains::lem::binary_tests"></a>`lem::binary_tests` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Adaptive binary tests).**
In a complex space of dimension $D$, let $T_{b_{<i}}$ be a Hermitian contraction for each prefix $b_{<i}=(b_1,\ldots,b_{i-1})$ of a sign sequence of length $m$. Suppose that to every $b\in\{-1,1\}^m$ we can assign a unit vector $v_b$ satisfying

$$
       b_i\langle v_b,T_{b_{<i}}v_b\rangle\ge\delta>0
                                          \qquad(1\le i\le m).
$$

Then $m\le2\delta^{-2}\log D$.

**Proof.**

First let $A$ be Hermitian and $T$ a Hermitian contraction. Write $F(t)=\operatorname{tr}\exp(A+tT)$ and $B=A+tT$. Differentiation gives

$$
  F'(t)=\operatorname{tr}(T e^B),\qquad
  F''(t)=\int_0^1\operatorname{tr}
                   \big(T e^{(1-u)B} T e^{uB}\big)\,du .
$$

For the first formula differentiate the power series and use cyclicity. For the second, differentiating $e^B$ gives the sum of all insertions of $T$ in its series. It equals $\int_0^1 e^{(1-u)B}T e^{uB}\,du$, since the coefficient of $B^a T B^b$ is $\int_0^1(1-u)^a u^b\,du/(a!b!)=1/(a+b+1)!$. The finite dimensional series converge absolutely and locally uniformly, including their derivatives.

In an eigenbasis of $B$ with eigenvalues $\beta_i$, convexity bounds the integrand by

$$
 \sum_{i,j}|T_{ij}|^2 e^{u\beta_i+(1-u)\beta_j}
    \le\sum_{i,j}|T_{ij}|^2 \big(u e^{\beta_i}+(1-u)e^{\beta_j}\big)
    \le F(t).
$$

The last inequality uses that each row and each column of a contraction has squared norm at most one. Thus $G(t)=(F(t)+F(-t))/2$ satisfies $G''\le G$, $G(0)=F(0)$ and $G'(0)=0$. For $t\ge0$,

$$
         G(t)=G(0)\cosh t+
             \int_0^t\sinh(t-s)(G''(s)-G(s))\,ds
                   \le F(0)e^{t^2/2}.
$$

The identity follows by integration by parts twice, and $\cosh t\le e^{t^2/2}$ follows termwise from $(2j)!\ge 2^j j!$.

Now let the signs be independent and uniform, and put $S_i=\sum_{j=1}^i b_j T_{b_{<j}}$. Conditional on $b_{<i}$, use the preceding estimate with $A=\theta S_{i-1}$, $T=T_{b_{<i}}$ and $t=\theta>0$. Iteration from $S_0=0$ yields

$$
       \mathbb E\operatorname{tr}e^{\theta S_m}\le D e^{m\theta^2/2}.
$$

Every realized $S_m$ has largest eigenvalue at least $\delta m$ by testing on $v_b$. Thus $e^{\theta\delta m}\le D e^{m\theta^2/2}$. Take $\theta=\delta$ and take logarithms. $\blacksquare$

---

<a id="7_local/3_chains::lem::short_chain"></a>`lem::short_chain` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [7_local/2_trace::def::trace_gap](2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Ordinary centralizers in a short ball).**
Let a local unitary model $\pi$ on $V_R$ have dimension $d$, trace gap $0<\gamma<1$ and error at most $\omega$ with $100\omega\le\gamma$. Suppose $u,v\ge1$ and $m$ successive strict drops of

$$
             V_v\cap\bigcap_{j\le i} C_G(x_j),
                              \qquad x_j\in V_u ,
$$

are witnessed, starting at $V_v$. If $R\ge 2u+4mv$, then

$$
                    m\le256\gamma^{-2}\log d .
$$

In particular, if $m_0=\lceil10^4\gamma^{-2}\log(2d)\rceil$ and $R\ge10(u+m_0v)$, there are fewer than $m_0$ strict drops. This also holds when the candidate set $V_v$ is replaced by a subset.

**Proof.**

Keep only the $m$ tests giving strict drops and renumber them. We can choose $y_i\in V_v$ with $[x_i,y_i]\ne1$ and $[x_j,y_i]=1$ for $j<i$. Deleting tests preserves these witnesses. The same selection works for strict drops inside any subset of $V_v$.

For a sign sequence $b$ put $e_i=(1+b_i)/2$ and define

$$
      w_b=y_m^{e_m}\cdots y_1^{e_1},\qquad
      v_b=d^{-1/2}\pi(w_b),\qquad
      a_i=y_{i-1}^{e_{i-1}}\cdots y_1^{e_1} .
$$

Here $a_1=1$. In the Hilbert–Schmidt space of dimension $d^2$, $v_b$ is a unit vector. The element $a_i$ is determined by $b_{<i}$. Since all $y_j$ for $j>i$ commute with $x_i$,

$$
         [x_i,w_b a_i^{-1}]=1\quad\Longleftrightarrow\quad b_i=-1.
$$

Define operators

$$
    L_i(A)=\tfrac12\big(\pi(x_i)A-A\pi(x_i)\big),\qquad
    R_i(A)=A\pi(a_i)^*,\qquad
    T_{b_{<i}}=R_i^*L_i^* L_i R_i-(\gamma/4) I .
$$

The first is contractive and the second is unitary. Hence $T_{b_{<i}}$ is a Hermitian contraction. Put $z=w_b a_i^{-1}$. Replacing $R_i v_b$ by $\pi(z)/\sqrt d$ costs at most $\omega$ in Hilbert–Schmidt norm. Multiplying the additive commutator on the right by $\pi(x_i)^*\pi(z)^*$ preserves its norm. In the resulting four-factor product the group commutator costs at most $3\omega/2$ after division by $2\sqrt d$. Every product used lies in $V_{2u+4mv}$. Both norms being compared are at most one. On squaring we obtain

$$
 \left|\|L_i R_i v_b\|_2^2-
      \tfrac12\big(1-d^{-1}\operatorname{Re}\operatorname{tr}\pi([x_i,z])\big)
                  \right|\le 5\omega .
$$

The subtracted expression equals zero for $b_i=-1$ and is at least $\gamma/2$ otherwise. Subtracting $\gamma/4$ from the quadratic form therefore gives signed margin at least $\gamma/8$. By [binary_tests](#7_local/3_chains::lem::binary_tests),

$$
               m\le2(8/\gamma)^2\log(d^2)=256\gamma^{-2}\log d .
$$

Applying this to the first $m_0$ strict drops proves the last assertion. $\blacksquare$

---

<a id="7_local/3_chains::lem::orbit_tests"></a>`lem::orbit_tests` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Testing a conjugacy orbit).**
In a finite group $G$ take $1\in S=S^{-1}$, sets $A,C\subseteq G$ and integers $m,L\ge1$. Write $A^D=\{gag^{-1}:a\in A,\ g\in D\}$. Assume that intersecting $C$ successively with centralizers of elements of $A^{S^m}$ gives fewer than $m$ strict drops, in any order.

There is a list of fewer than $m$ elements of $A^{S^m}$ with the following property. If $y$ commutes with the list and $y^{S^L}\subseteq C$, then $y$ commutes with $A^{S^L}$. If in addition

$$
          h\big((\{1\}\cup A^{S^L})^L\big)<L\log2,
$$

the same list tests commutation with $A^{\langle S\rangle}$, even when $A$ is not contained in $\langle S\rangle$. The displayed condition holds in particular if $\log|G|<L\log2$.

**Proof.**
Put $E_j=C\cap C_G(A^{S^j})$, with $C_G$ denoting the pointwise centralizer. The $m$ transitions from $E_0$ through $E_m$ cannot all be strict, since each strict transition would supply a new test and a witness passing all earlier tests. Choose $j<m$ with $E_j=E_{j+1}$. Test the members of $A^{S^j}$ one at a time on $C$, keeping only those causing a strict drop. This gives the required list for membership in $E_j$ within $C$.

If $z\in E_j$ and $s\in S$ with $z^s\in C$, then $z^s\in E_j$. Indeed $z\in E_{j+1}$ and $[z^s,a^g]=[z,a^{s^{-1}g}]^s$ for $a\in A$, $g\in S^j$. Thus every $y$ as above passing the list satisfies $y^{S^L}\subseteq E_j$. Moving the conjugations back proves the first assertion.

If the subgroups $\langle A^{S^i}\rangle$ strictly increase through all $L$ steps, choose at each step one new generator outside the preceding subgroup. As in [short_closure](../1_foundations/1_notation.md#1_foundations/1_notation::lem::short_closure), taking or omitting each in turn gives $2^L$ distinct products in the displayed set. Thus under the extra condition two consecutive subgroups agree. The common subgroup is invariant under $S$ and contains the full orbit. $\blacksquare$

---

<a id="7_local/3_chains::lem::radical_test"></a>`lem::radical_test` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (A short test for the soluble radical).**
Let $H=\langle A\rangle$, $1\in A=A^{-1}$ and $h(H)\le X$. Write $K=\log X$ with $X$ sufficiently large. Let $\beta$ be a homomorphism on $H$. Suppose that for some integer $1\le m=O(K)$ every $w\in A^{X^{12}}$ with $\beta(w)\ne1$ satisfies

$$
                 \beta([w,w^a])\ne1\qquad\text{for some }a\in A^m .
$$

For $J\le H$, let $z\in A^{X^2}$ belong to a soluble normal subgroup of $J$. If $z^g\in J$ for every $g\in A^{\lceil K^9\rceil}$, then $\beta(z)=1$.

**Proof.**
Put $d=\lceil4\log_2 X\rceil$, $r=dm$ and $U=\langle z^g:g\in A^r\rangle$. Write $R$ for the soluble normal subgroup. For each $g\in A^r$ we have $g^{-1}Ug\le J$ since $2r\le K^9$. Hence $z^g\in U\cap R^g$, a soluble normal subgroup of $U$. Their product is soluble by closure under extensions and contains all generators. Thus $U^{(d)}=1$ by [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words).

If $\beta(z)\ne1$, start at $w_0=z$ and take $w_{i+1}=[w_i,w_i^{a_i}]$ with $a_i\in A^m$ and nontrivial image. This works for $d$ steps since the length changes from $t$ to at most $4t+4m$, giving an upper bound $4^d(X^2+2m)<X^{12}$. Expanding the conjugations, each leaf of the depth $d$ commutator is a conjugate of $z$ by at most $dm$ letters. Thus $w_d\in U^{(d)}$, a contradiction. $\blacksquare$

---

<a id="7_local/3_chains::lem::quotient_chain"></a>`lem::quotient_chain` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (One centralizer quotient).**
Take $K=\log X\to\infty$, $H\le T$ with increasing balls $V_u$ in $T$, $a\ge1$ and $N\triangleleft H$ generated by $N\cap V_a$. Let a local unitary model $\pi$ on $V_{aX^2}$ have dimension $d\le X^{10}$, error at most $X^{-50}$ and fixed trace gap $0<\gamma\le1$.

In $H/C_H(N)$ every chain of successive intersections with point centralizers has fewer than $\lceil10^6\gamma^{-2}K\rceil$ strict drops, provided the tests and the witnesses of strict drops all lift to $H\cap V_a$. One may start with any subset of the quotient.

**Proof.**

1. **A weight on matrix space.** On the complex Hilbert–Schmidt space of $d$ by $d$ matrices put $R(x)M=\pi(x)M\pi(x)^*$ and $T_y M=\pi(y)M$. The conjugation model $R$ has error at most $2X^{-50}$. Take

   $$
      \mathcal U=\{R(x):x\in H\cap V_a\}
                 \cup\{T_y:y\in N\cap V_a\}.
   $$

   At each integer step $t\ge1$ maximize the entropy $-\operatorname{tr}(\rho\log\rho)$ of a state $\rho$ in the convex hull of the rank-one operators $|b\rangle\langle b|$ for $b\in\mathcal U^t(I/\sqrt d)$. The maxima exist by compactness and increase weakly since $I\in\mathcal U$. They lie in $[0,2\log d]$ since a state has at most $d^2$ eigenvalues summing to one.

   Choose $1\le t<\lceil K^3\rceil$ with increase to the next step $O(K^{-2})$. Write $\rho$ for a maximizing state at $t$ and $B=\sqrt\rho$. For $U\in\mathcal U$ the midpoint of $\rho$ and $U\rho U^*$ is feasible at $t+1$. Hence [square_roots](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::square_roots) gives

   $$
            \|B\|_2=1,\qquad \|UB-BU\|_2=O(K^{-1}).
   $$

2. **Detecting the kernel.** For $g\in H\cap V_{aX}$ we claim

   $$
     \|(R(g)-I)B\|_2
         \begin{cases}
              =o(1) & g\in C_H(N),\\
              \ge\sqrt\gamma/2 & g\notin C_H(N).
         \end{cases}
   $$

   For any operator $F$, $\|FB\|_2^2$ averages $\|Fb\|_2^2$ over the convex combination for $\rho$. Each $b$ is exactly a unitary divided by $\sqrt d$, and within $2tX^{-50}$ of $\pi(n)/\sqrt d$ for some $n\in N\cap V_{2ta}$, by normality and local multiplication. If $g$ centralizes $N$, the latter vector changes by at most $2X^{-50}$ under $R(g)$, giving the first assertion. These computations use radius at most $(4t+4X+4)a<aX^2$.

   Otherwise choose $y\in N\cap V_a$ not commuting with $g$. For every $b$,

   $$
       \|(R(g)T_y-T_y R(g))b\|_2
           =d^{-1/2}\|\pi(g)\pi(y)-\pi(y)\pi(g)\|_2
           \ge\sqrt{2\gamma}-3X^{-50},
   $$

   by comparison with $\pi([g,y])-I$ after right multiplication by $\pi(g)^*\pi(y)^*$. The lower bound holds with $B$ in place of $b$ by averaging. Replace $R(g)$ in the additive commutator by $R(g)-I$ and move $T_y$ past $B$ at cost $O(K^{-1})$. The upper bound $2\|(R(g)-I)B\|_2+O(K^{-1})$ proves the claim.

3. **Reading the witnesses.** Suppose there are $m=\lceil10^6\gamma^{-2}K\rceil$ strict drops. Lift the corresponding tests and removed witnesses to $x_i,y_i\in H\cap V_a$. Modulo $C_H(N)$ each $x_i$ commutes with the later witnesses but fails to commute with $y_i$. For signs $b_i$ put

   $$
       e_i=(1+b_i)/2,\qquad
       w=y_m^{e_m}\cdots y_1^{e_1},\qquad
       p_i=y_{i-1}^{e_{i-1}}\cdots y_1^{e_1}.
   $$

   Then $c=[x_i,w p_i^{-1}]$ lies in $C_H(N)$ exactly when $b_i=-1$. Encode the signs by the unit vector $v=B R(w)$ in dimension $d^4$. Given the preceding signs use the contraction

   $$
       Q(M)=\tfrac12\big(R(x_i)M R(p_i)^*-M R(p_i)^*R(x_i)\big).
   $$

   Commute $R(x_i)$ past $B$ in $Q(v)$ and replace $R(w)R(p_i)^*$ by $R(z)$ for $z=w p_i^{-1}$. Right multiplication by $R(x_i)^* R(z)^*$ gives the modeled commutator minus the identity with left weight $B/2$. The total Hilbert–Schmidt error is $O(K^{-1}+X^{-50})$, with all products in $V_{(4m+2)a}\subseteq V_{aX}$. Normality of $R(c)-I$ gives

   $$
          \|Q(v)\|_2=\tfrac12\|B(R(c)-I)\|_2+o(1)
                     =\tfrac12\|(R(c)-I)B\|_2+o(1).
   $$

   Therefore $Q^*Q-(\gamma/32)I$ is a Hermitian contraction with signed margin at least $\gamma/64$. By [binary_tests](#7_local/3_chains::lem::binary_tests),

   $$
                 m\le2(64/\gamma)^2\log(d^4)
                        \le327680\gamma^{-2}K<m .
   $$

   This contradiction proves the assertion. $\blacksquare$
