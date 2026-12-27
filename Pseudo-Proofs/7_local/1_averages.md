---
namespace: 7_local/1_averages
imports:
  - ../1_foundations/1_notation.md
---

# Averages of conjugates and a spectral projection

We use the operator norm and the unnormalized Hilbert–Schmidt norm<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>. Conjugation of matrices in this module is exact. When a conjugating matrix is a product of model matrices, we keep track of a group word for that product.

---

<a id="7_local/1_averages::as::averaging"></a>`as::averaging` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Assumption (A model on increasing balls).**
Let $X$ be sufficiently large, $\log|G|\le X$, and let $(V_t)$ be increasing balls in $G$. Fix $s\ge1$ and put

$$
 \begin{gathered}
     k=10^{12},\qquad \eta=1/k,\qquad J=10^{90},\\
     l=\lceil s X^{4k+10}\rceil,\qquad R\ge sX^{10k}.
 \end{gathered}
$$

Let $\pi$ be a local unitary model on $V_R$ of dimension $d\le X^3$ and error at most $X^{-1000}$. All constants in this module are absolute.

---

<a id="7_local/1_averages::lem::short_average"></a>`lem::short_average` << [as::averaging](#7_local/1_averages::as::averaging), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Averaging over a single ball).**
There is an integer $v$ with $l\le v\le lX^{1500}$ such that the positive trace preserving map

$$
             \mathcal M(B)=\frac1{|V_v|}
                     \sum_{g\in V_v}\pi(g)B\pi(g)^*
$$

satisfies

$$
       \|\pi(u)\mathcal M(B)-\mathcal M(B)\pi(u)\|
                       \le 4X^{-1000}\|B\|
                    \qquad (u\in V_l).
$$

It is a contraction in both matrix norms.

**Proof.**

Put $L=\lfloor X^{1500}\rfloor$. If every ratio $|V_{(i+1)l}|/|V_{il}|$ for $1\le i\le L$ exceeded $1+X^{-1000}$, then

$$
      \log|G|\ge\log|V_{(L+1)l}|>
            L\log(1+X^{-1000})\ge \tfrac12 L X^{-1000}>X .
$$

Take $v=il$ for a ratio at most $1+X^{-1000}$. For $u\in V_l$ the sets $uV_v$ and $V_v$ have the same size, and their union is contained in $V_{v+l}$. Their symmetric difference has size at most $2X^{-1000}|V_v|$. Also $v+l\le R$.

In $\pi(u)\mathcal M(B)\pi(u)^*$ replace $\pi(u)\pi(g)$ by $\pi(ug)$. The two factors on either side of $B$ cost at most $2X^{-1000}\|B\|$ in total. The symmetric difference costs at most the same amount when we return to the average on $V_v$. Multiplying on the right by $\pi(u)$ gives the estimate. Each summand is a positive trace preserving isometry in both norms, so its average has the asserted properties. $\blacksquare$

---

<a id="7_local/1_averages::lem::interleaved_average"></a>`lem::interleaved_average` << [as::averaging](#7_local/1_averages::as::averaging), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Interleaving a fixed unitary).**
Fix $v$ and $\mathcal M$ as in [short_average](#7_local/1_averages::lem::short_average). Let $W$ be a unitary matrix, $0\preceq B\preceq4I$ and $r=\operatorname{tr}B$. There is a finite distribution of products $L$ of at most $J$ factors $\pi(g)$ with $g\in V_v$ and at most $J$ factors $W$, for which

$$
 \begin{gathered}
 M=\mathbb E\, LBL^*,\qquad 0\preceq M\preceq4I,\qquad
     \operatorname{tr}M=r,\\
 \max_{u\in V_l}\|\pi(u)M-M\pi(u)\|\le16 X^{-1000},\qquad
             \|MW-WM\|_2^2\le16r/J .
 \end{gathered}
$$

If $W=\pi(w)$ with $w\in V_t$ and $J(v+t)\le R$, each product has a corresponding $g_L\in V_{J(v+t)}$ satisfying $\|L-\pi(g_L)\|\le2J X^{-1000}$.

**Proof.**

Set $M_0=\mathcal M(B)$ and

$$
              M_{j+1}=\mathcal M\left((M_j+WM_jW^*)/2\right)
                                \qquad(0\le j<J).
$$

The trace and positive order bounds hold at every step. The commutator estimate on $V_l$ follows from [short_average](#7_local/1_averages::lem::short_average) applied to the argument of the outermost average. The parallelogram identity and Hilbert–Schmidt contraction give

$$
 \begin{aligned}
  \|M_{j+1}\|_2^2
    &\le \tfrac12(\|M_j\|_2^2+\|WM_jW^*\|_2^2)
                           -\tfrac14\|M_j-WM_jW^*\|_2^2\\
    &= \|M_j\|_2^2-\tfrac14\|M_j W-WM_j\|_2^2 .
 \end{aligned}
$$

Since $\|M_0\|_2^2\le4r$, one of $M_0,\ldots,M_{J-1}$ has the required bound. Expanding that average gives products with one initial short factor and at most $J-1$ further pairs, each consisting of a short factor and an optional $W$. Multiplying the corresponding group elements in the same order gives $g_L$. All partial products belong to $V_{J(v+t)}$, so the error follows from the product estimate for a [model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model). $\blacksquare$

---

<a id="7_local/1_averages::lem::spectral_block"></a>`lem::spectral_block` << [as::averaging](#7_local/1_averages::as::averaging), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (A cut with two commutator bounds).**
Let $W$ be unitary, $0\preceq M\preceq4I$ and $r=\operatorname{tr} M$. Suppose

$$
  \max_{g\in V_l}\|\pi(g)M-M\pi(g)\|\le16X^{-1000},\qquad
                  \|MW-WM\|_2^2\le16r/J .
$$

There is a spectral projection $P$ of $M$ such that, with $F=I-P$,

$$
 \begin{gathered}
    \operatorname{rank}P\le r/\eta,\qquad FMF\preceq2\eta F,\\
    \|PW-WP\|_2^2\le10^{-20}r,\qquad
         \max_{g\in V_l}\|\pi(g)P-P\pi(g)\|\le X^{-980}.
 \end{gathered}
$$

**Proof.**

In an eigenbasis of $M$ write $\alpha_i$ for the eigenvalues and $P_u$ for the projection onto those greater than $u$. For $\eta\le u\le2\eta$ the rank and complementary spectrum bounds hold. The squared difference of the two diagonal entries of $P_u$ at $i,j$ integrates to at most $|\alpha_i-\alpha_j|$, and vanishes when both eigenvalues are below $\eta$. Therefore

$$
 \begin{aligned}
  \int_{\eta}^{2\eta}\|P_u W-WP_u\|_2^2\,du
    &\le\sum_{\max(\alpha_i,\alpha_j)\ge\eta}
                 |W_{ij}|^2|\alpha_i-\alpha_j|\\
    &\le\left(\sum_{\max(\alpha_i,\alpha_j)\ge\eta}|W_{ij}|^2\right)^{1/2}
            \left(\sum_{i,j}|W_{ij}|^2(\alpha_i-\alpha_j)^2\right)^{1/2}\\
    &\le\sqrt{2r/\eta}\,\|MW-WM\|_2
     \le 4r\sqrt{2/(\eta J)} .
 \end{aligned}
$$

At most $r/\eta$ eigenvalues are at least $\eta$. The corresponding rows and columns of $W$ each have squared norm one, which bounds the first factor. Exclude points at distance less than $X^{-10}$ from the spectrum. This removes length at most $2dX^{-10}=o(\eta)$, so a remaining point satisfies

$$
             \|P_u W-WP_u\|_2^2\le 8r\sqrt{2/(\eta^3 J)}
                                            \le10^{-20}r .
$$

For this cut, two eigenvalues on opposite sides are separated by at least $X^{-10}$. Every entry of $\pi(g)$ joining the two sides is thus bounded by $16X^{-990}$, by dividing the corresponding entry of its commutator with $M$ by the eigenvalue difference. These entries, up to signs, are the only possibly nonzero entries of $\pi(g)P_u-P_u\pi(g)$. Its operator norm is at most $16dX^{-990}\le X^{-980}$. Take $P=P_u$. $\blacksquare$
