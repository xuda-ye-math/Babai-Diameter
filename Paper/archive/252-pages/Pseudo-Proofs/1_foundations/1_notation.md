---
namespace: 1_foundations/1_notation
imports: []
---

# Word metrics, scales and local unitary models

The groups whose orders or diameters we estimate are finite. Logarithms are natural unless a base is indicated. We write $N\triangleleft H$ for a normal subgroup, allowing $N=H$. Write $1$ for the group identity and $I$ for the identity operator. We use $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$.

---

<a id="1_foundations/1_notation::def::diameter"></a>`def::diameter`

**Definition (Undirected word diameter).**
For a group $G$ and a generating set $S$, a word of length $j$ is a product of $j$ letters from $S\cup S^{-1}$. The empty word represents the identity. Write $|g|_S$ for the least such length representing $g$. For real $s\ge 0$ set

$$
 B_s=B_s(G,S)=\{g:|g|_S\le s\},\qquad
 \Delta(G,S)=\max_{g\in G}|g|_S,\qquad
 \Delta(G)=\max_{\langle S\rangle=G}\Delta(G,S).
$$

Left translation identifies paths from $x$ to $y$ in the undirected Cayley graph with words for $x^{-1}y$. Thus $\Delta(G,S)$ is the graph diameter. We may replace $S$ by $\{1\}\cup S\cup S^{-1}$ without changing any ball. When $1\in S=S^{-1}$, write $S^t=S^{\lfloor t\rfloor}$ for real $t\ge0$, with $S^0=\{1\}$. Thus $B_t=S^t$.

---

<a id="1_foundations/1_notation::def::scale"></a>`def::scale`

**Definition (Ambient scale).**
Unless a local volume bound is specified, $X$ is an integer with $X\ge\log |G|$. A subgroup, quotient or section inherits this order bound. When only the size of a specified ball is bounded, we say so explicitly. Write $h(A)=\log|A|$ for a nonempty finite set. All generating sets used as alphabets are symmetric and contain $1$.

Asymptotic statements are along sequences with $X\to\infty$. The symbol $\ll$ denotes a bound up to a positive constant. Constants are absolute unless a dependence is specified. A local size parameter in a lemma is bound within that lemma. We specify its value at each application. A uniform $o$ estimate over a family means that the supremum of the absolute error divided by the stated scale tends to zero.

---

<a id="1_foundations/1_notation::def::balls"></a>`def::balls`

**Definition (Increasing balls).**
A system $(V_s)_{s>0}$ of balls in $G$ consists of symmetric subsets containing $1$ with

$$
        V_s\subseteq V_t\quad(s\le t),\qquad V_s V_t\subseteq V_{s+t}.
$$

There is no generation requirement. In particular, a word of length $m\ge 1$ on a subset of $V_s$ belongs to $V_{ms}$. We write $C_G(x)=\{g\in G:gx=xg\}$ for the centralizer of $x$.

---

<a id="1_foundations/1_notation::def::norms"></a>`def::norms`

**Definition (Operator and Hilbert–Schmidt norms).**
On complex Hilbert spaces the inner product is linear in its second argument. For matrices we use the ordinary trace $\operatorname{tr}$, the operator norm $\|\cdot\|$ and the unnormalized Hilbert–Schmidt norm

$$
       \|A\|_2^2=\operatorname{tr}(A^*A),\qquad
       \langle A,B\rangle=\operatorname{tr}(A^*B).
$$

The adjoint is written $A^*$. Matrix inequalities between self-adjoint matrices use positive semidefinite order. All spaces supporting a matrix model are finite dimensional.

---

<a id="1_foundations/1_notation::def::model"></a>`def::model` << [def::norms](#1_foundations/1_notation::def::norms)

**Definition (Local unitary model).**
Let $\Omega=\Omega^{-1}\subseteq G$ contain $1$. A local unitary model of dimension $d\ge1$ and error at most $\epsilon$ on $\Omega$ is a map $\pi:\Omega\to\mathrm U(d)$ with

$$
 \pi(1)=I,\qquad \pi(x^{-1})=\pi(x)^*,\qquad
 \|\pi(xy)-\pi(x)\pi(y)\|\le\epsilon
                     \quad(x,y,xy\in\Omega).
$$

Separation from the identity or from the scalar matrices is a separate hypothesis. If $g_1,\ldots,g_j$ and all their initial products belong to the domain, the corresponding product error is at most $(j-1)\epsilon$ for $j\ge1$, by induction using unitarity.

---

<a id="1_foundations/1_notation::def::coefficient"></a>`def::coefficient` << [def::model](#1_foundations/1_notation::def::model), [def::norms](#1_foundations/1_notation::def::norms)

**Definition (Weighted coefficient).**
A state is a positive semidefinite matrix $\rho$ of trace one. On the domain of a model put

$$
    f_\rho(x)=\operatorname{tr}(\rho\pi(x)),\qquad
    T(C)=\min_{\rho}\ \max_{x\in C\setminus\{1\}}|f_\rho(x)|
                      \quad(C\subseteq\Omega\text{ finite}),
$$

taking an empty maximum to be zero. The minimum exists by compactness. For any factorization $\rho=\gamma\gamma^*$, including rectangular $\gamma$, this coefficient equals $\langle\gamma,\pi(x)\gamma\rangle$ and $\|\gamma\|_2=1$.

---

<a id="1_foundations/1_notation::lem::matrix_packing"></a>`lem::matrix_packing` << [def::model](#1_foundations/1_notation::def::model), [def::scale](#1_foundations/1_notation::def::scale)

**Lemma (Packing in operator norm).**
Let $B$ be a nonempty finite set of group elements. Suppose the domain of a local model of dimension $d$ contains $B$ and $B^{-1}B$, its error is at most $\alpha/2$ and $\|\pi(z)-I\|\ge\alpha>0$ for $1\ne z\in B^{-1}B$. Then

$$
                       h(B)\le2d^2\log(1+4/\alpha).
$$

**Proof.**
For distinct $x,y\in B$, the product estimate and inversion give $\|\pi(x)^*\pi(y)-I\|\ge\alpha/2$. The open operator norm balls of radius $\alpha/4$ about the images are disjoint and lie in the ball of radius $1+\alpha/4$ about zero. Compare Lebesgue volumes in real dimension $2d^2$. $\blacksquare$

---

<a id="1_foundations/1_notation::lem::short_closure"></a>`lem::short_closure` << [def::diameter](#1_foundations/1_notation::def::diameter), [def::balls](#1_foundations/1_notation::def::balls)

**Lemma (Generation from local volume).**
Let $(V_t)$ be increasing balls in a finite group $G$. Let $L\ge1$ be an integer and $r,t>0$.

1. If $\log|V_{Lt}|<L\log2$, then every $A\subseteq V_t$ has a subset of fewer than $L$ elements generating $\langle A\rangle$.
2. Suppose $H=\langle B\rangle$, where $B\subseteq V_r$ is symmetric and contains $1$. Let $A\subseteq H\cap V_t$. If $\log|V_{L(t+2Lr)}|<L\log2$, then the conjugates $a^g$ with $a\in A$ and $g\in B^L$ generate the normal closure of $A$ in $H$.

**Proof.**

1. **Generators.** Whenever $a_i\notin\langle a_1,\ldots,a_{i-1}\rangle$ for $1\le i\le L$, all products $a_1^{e_1}\cdots a_L^{e_L}$ with $e_i\in\{0,1\}$ are distinct. Indeed, in an equality cancel the suffix following the last difference. This expresses the element at that index as a product of earlier elements and their inverses. Thus the process of adjoining elements of $A$ outside the current subgroup must finish before $L$ choices, since all these products would belong to $V_{Lt}$.

2. **Conjugates.** Put $H_i=\langle a^g:a\in A,\ g\in B^i\rangle$. If $H_i=H_{i+1}$, conjugating $H_i$ by each element of $B$ gives a subgroup of $H_i$. Symmetry shows that $H_i$ is normal in $H$, hence is the required closure.

   Otherwise strict growth from $H_0$ through $H_L$ would give conjugates $a_i'\in H_i\setminus H_{i-1}$ of radius at most $t+2Lr$ for $1\le i\le L$. The $2^L$ products just considered would lie in $V_{L(t+2Lr)}$, a contradiction. $\blacksquare$

---

<a id="1_foundations/1_notation::lem::normal_generation"></a>`lem::normal_generation` << [def::scale](#1_foundations/1_notation::def::scale), [def::diameter](#1_foundations/1_notation::def::diameter)

**Lemma (Short normal generation).**
Let $G$ have a symmetric generating set $S$ containing $1$, with $\log|G|\le X$. For any subset $E\subseteq G$, the conjugates $gEg^{-1}$ with $|g|_S\le\lceil2X\rceil$ together generate the normal closure of $E$. If $G$ is nonabelian simple and $x,y\ne1$, there is such a $g$ with $[x,gyg^{-1}]\ne1$.

**Proof.**
For the trivial group the conclusion is immediate. Otherwise take $V_t=G$ for all $t$, and use part 2 of [short_closure](#1_foundations/1_notation::lem::short_closure) with $L=\lceil2X\rceil$ and $B=S$. Indeed $\log|G|\le X<L\log2$. In the simple case the normal closure of $y$ is all of $G$, so an element centralizing all these conjugates would belong to the trivial center. $\blacksquare$

---

<a id="1_foundations/1_notation::lem::polar"></a>`lem::polar` << [def::model](#1_foundations/1_notation::def::model), [def::norms](#1_foundations/1_notation::def::norms)

**Lemma (Compression to an almost invariant subspace).**
Let $\pi$ be a local unitary model of error $\epsilon$ on $\Omega$. Let $E$ be a nonzero orthogonal projection with $\|E\pi(x)-\pi(x)E\|\le\eta<1$ for every $x\in\Omega$. On the range of $E$, write $T_x=E\pi(x)E$. The unitary polar factors $\sigma(x)$ of $T_x$ give a local unitary model of error at most $\epsilon+4\eta^2$, with $\|\sigma(x)-T_x\|\le\eta^2$.

**Proof.**
Both off-diagonal blocks of $\pi(x)$ have norm at most $\eta$. Thus for $x,y,xy\in\Omega$,

$$
 \begin{aligned}
  0\preceq I-T_x^*T_x&=E\pi(x)^*(I-E)\pi(x)E\preceq\eta^2 I,\\
  \|T_{xy}-T_xT_y\|&\le\epsilon+\|E\pi(x)(I-E)\pi(y)E\|
                      \le\epsilon+\eta^2.
 \end{aligned}
$$

The singular values lie in $[\sqrt{1-\eta^2},1]$, so the invertible $T_x$ differs from its polar factor by at most $\eta^2$. Uniqueness preserves identity and inversion. Replacing three contractions by their polar factors adds at most $3\eta^2$ to the product error. $\blacksquare$
