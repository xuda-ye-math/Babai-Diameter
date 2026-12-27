---
namespace: 1_foundations/1_notation
imports: []
---

# Word metrics, scales and local unitary models

All groups in the diameter argument are finite. Logarithms are natural unless a base is indicated. We write $N\triangleleft H$ for a normal subgroup, allowing $N=H$. Write $1$ for the group identity and $I$ for the identity operator. We use $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$.

---

<a id="1_foundations/1_notation::def::diameter"></a>`def::diameter`

**Definition (Undirected word diameter).**
For a group $G$ and a generating set $S$, a word of length $j$ is a product of $j$ letters from $S\cup S^{-1}$. The empty word represents the identity. Write $|g|_S$ for the least such length representing $g$. For real $s\ge 0$ set

$$
 B_s=B_s(G,S)=\{g:|g|_S\le s\},\qquad
 \Delta(G,S)=\max_{g\in G}|g|_S,\qquad
 \Delta(G)=\max_{\langle S\rangle=G}\Delta(G,S).
$$

Left translation identifies paths from $x$ to $y$ in the undirected Cayley graph with words for $x^{-1}y$. Thus $\Delta(G,S)$ is the graph diameter. We may replace $S$ by $\{1\}\cup S\cup S^{-1}$ without changing any ball. In a maximization involving the size of the generating set we always take symmetric sets containing $1$.

---

<a id="1_foundations/1_notation::def::scale"></a>`def::scale`

**Definition (Ambient scale).**
We use an integer $X\ge\log |G|$. A subgroup, quotient or section of $G$ keeps the same ambient upper bound $X$. Asymptotic statements are along sequences with $X\to\infty$. When the additional parameter $u>0$ is used in a scale comparison it satisfies

$$
               \log X=o(u),\qquad u\le (\log X)^3,\qquad Q=e^u .
$$

In particular $X^A=Q^{o(1)}$ for every fixed $A$, and $u\log X=o(X)$. The symbol $\ll$ denotes a bound up to a positive constant. Constants are absolute unless a dependence is specified. A uniform $o$ estimate over a family means that the supremum of the absolute error divided by the stated scale tends to zero.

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
                      \quad(C\subseteq\Omega),
$$

taking an empty maximum to be zero. The minimum exists by compactness. For any factorization $\rho=\gamma\gamma^*$, including rectangular $\gamma$, this coefficient equals $\langle\gamma,\pi(x)\gamma\rangle$ and $\|\gamma\|_2=1$.

---

<a id="1_foundations/1_notation::lem::normal_generation"></a>`lem::normal_generation` << [def::scale](#1_foundations/1_notation::def::scale), [def::diameter](#1_foundations/1_notation::def::diameter)

**Lemma (Short normal generation).**
Let $G$ have a symmetric generating set $S$ containing $1$, with $\log|G|\le X$. For any subset $E\subseteq G$, the conjugates $gEg^{-1}$ with $|g|_S\le\lceil2X\rceil$ together generate the normal closure of $E$. If $G$ is nonabelian simple and $x,y\ne1$, there is such a $g$ with $[x,gyg^{-1}]\ne1$.

**Proof.**
Let $H_i$ be the subgroup generated using conjugators of length at most $i$. If $H_i=H_{i+1}$, every generator normalizes $H_i$, so the normal closure has been reached. Every strict inclusion at least doubles the order. There are at most $X/\log 2<2X$ strict inclusions when $X>0$, and the trivial group is immediate. In the simple case the normal closure of $y$ is all of $G$. An element centralizing all the indicated conjugates would belong to the trivial center. $\blacksquare$
