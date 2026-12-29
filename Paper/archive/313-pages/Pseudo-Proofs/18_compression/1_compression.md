---
namespace: 18_compression/1_compression
imports: []
---

# Simultaneous compression on a common subspace

---

<a id="18_compression/1_compression::def::local"></a>`def::local`

**Definition (Local exact action and displacement).**
On a symmetric set $B$ containing the identity, an exact local unitary action is a family $U_g$ with $U_1=I$ and $U_xU_y=U_{xy}$ whenever $x,y,xy\in B$. In particular $U_{x^{-1}}=U_x^*$. All spaces are complex and finite dimensional. Here $\|A\|_2^2=\operatorname{tr}(A^*A)$ is unnormalized. For an orthogonal projection $P$ of rank $p\ge1$, put

$$
    c_P(U)=\|PU-UP\|_2/\sqrt p,\qquad
    d_P(U)=\|(U-I)P\|_2/\sqrt p .
$$

---

<a id="18_compression/1_compression::def::partition"></a>`def::partition` << [def::local](#18_compression/1_compression::def::local)

**Definition (Partition of a joint spectrum).**
Take orthogonal projections $E_\omega$ resolving $I$, and write $\mu(\omega)=\operatorname{tr}(PE_\omega)/p$. For a partition $\mathcal C$ of the indices let $E_C=\sum_{\omega\in C}E_\omega$. Write $L(\mathcal C)$ for the entropy of the class with law $\mu$, in nats, and put

$$
 T=\sum_C E_CPE_C,\qquad
 e(\mathcal C)=p^{-1}\sum_{C\ne C'}\|E_CPE_{C'}\|_2^2
              =p^{-1}\operatorname{tr}(T-T^2).
$$

The equality follows by orthogonality and $\operatorname{tr}T=\operatorname{tr}P^2=p$.

---

<a id="18_compression/1_compression::lem::entropy"></a>`lem::entropy` << [def::partition](#18_compression/1_compression::def::partition)

**Lemma (Small classes).**
The total mass of classes of mass less than $1/(2p)$ is at most $2e(\mathcal C)$. If there are at most $2^j$ classes, then

$$
              L(\mathcal C)\le\log(4p)+2j e(\mathcal C).
$$

**Proof.**
On a small class the trace of $T$ is below $1/2$, so $T-T^2\succeq T/2$ there. For entropy, first distinguish the two sizes, then use at most $2p$ classes above the threshold and $2^j$ below it. The entropy bound $\log q$ for $q$ symbols follows by concavity of $\log$ applied to the reciprocal probabilities. $\blacksquare$

---

<a id="18_compression/1_compression::lem::partition"></a>`lem::partition` << [def::partition](#18_compression/1_compression::def::partition)

**Lemma (Partition by phase values).**
Let $U_y=\sum_\omega \omega(y)E_\omega$ for $y\in D$ be a finite family of unitaries with $c_P(U_y)\le\epsilon$. Suppose $0<\tau<1/4$ and $10^6\epsilon\log(4p)\le\tau^4$. There is a partition given by simultaneous binary tests on real or imaginary parts of the values $\omega(y)$ with

$$
 e(\mathcal C)\le\tau^2/200,\qquad
 \sum_C\min_{|\zeta|=1}\sum_{\omega\in C}\mu(\omega)|\omega(y)-\zeta|^2
       \le\tau^2\quad(y\in D).
$$

**Proof.**
Start with one class. Put $m=\lceil100\log(4p)/\tau^2\rceil$. If the second bound fails at $y$, sample a class by mass and two independent indices $\omega,\omega'$ conditionally inside it. Using $\omega'(y)$ as candidate phase shows $\mathbb E|\omega(y)-\omega'(y)|^2>\tau^2$. Thus for one component $\alpha$, real or imaginary, the expected square difference exceeds $\tau^2/2$.

Cut all classes by one threshold uniform on $[-1,1]$ for $\alpha$. The expected separation probability is $\mathbb E|\alpha-\alpha'|/2>\tau^2/8$. For a binary law its entropy bounds the disagreement probability of two independent draws, by $-\log x\ge1-x$. Thus the expected gain in $L$ exceeds $\tau^2/8$.

The newly separated matrix entries give

$$
 \mathbb E\Delta e\le\frac1{2p}\sum_{\omega,\omega'}
   \|E_\omega PE_{\omega'}\|_2^2|\omega(y)-\omega'(y)|
 \le\frac{\|P\|_2\|PU_y-U_yP\|_2}{2p}\le\epsilon/2 .
$$

Choose a cut increasing $L-4m e$ by at least $\tau^2/16$, possible by the bound on $\epsilon$. Up to $m$ steps this quantity is bounded above by $\log(4p)-2m e$ by [entropy](#18_compression/1_compression::lem::entropy). Hence the construction stops before $m$ steps and $2m e\le\log(4p)$ there. $\blacksquare$

---

<a id="18_compression/1_compression::lem::joint"></a>`lem::joint` << [def::local](#18_compression/1_compression::def::local)

**Lemma (One compression for a commuting family and its centralizer).**
Suppose $U$ is an exact local action on $B$ and $c_P(U_g)\le\epsilon$ for $g\in B$. Take $D,H\subseteq B$ such that the $U_y$ for $y\in D$ commute pairwise and commute with every $U_h$ for $h\in H$. Let $0<\tau<1/4$ and $10^6\epsilon\log(4p)\le\tau^4$.

There are a block decomposition of $P$'s image and unitaries $\sigma(g)$ on it preserving identity and inverses exactly, with $\sigma(D)$ scalar on each block, $\sigma(H)$ preserving every block, and

$$
    \|U_gP-\sigma(g)P\|_2\le10\tau\sqrt p \quad(g\in B).
$$

The normalized Hilbert–Schmidt multiplication defect on local triples is at most $30\tau$. For a product of $m$ letters in $B$ with all prefixes in $B$, the product of their $\sigma$ matrices on $P$ differs from the true product on $P$ by at most $10m\tau\sqrt p$ in $\|\cdot\|_2$.

**Proof.**
Apply [partition](#18_compression/1_compression::lem::partition) to the joint eigenspaces for $D$. Diagonalize $T$ within the classes and let $Q$ project onto $p$ eigenvectors with largest eigenvalues. Then

$$
   \operatorname{tr}(QP)=\operatorname{tr}(QT)\ge\operatorname{tr}(T^2)=p(1-e).
$$

Indeed $0\preceq T\preceq I$ and $\operatorname{tr}T=p$, so using its eigenvalues as weights gives at most the sum of the largest $p$. Thus $\|P-Q\|_2^2\le2pe$. Take a unitary polar factor $J$ of $QP$ from the image of $P$ onto that of $Q$, extending on the null space. By $1-a\le1-a^2$ for the singular values $a$ of this restriction,

$$
            \|(J-I)P\|_2^2\le2\|(I-Q)P\|_2^2\le2pe .
$$

Split $Q$ by the projections $E_C$. For $y\in D$ let $Z_y$ on the original space be given by the optimizing phases on classes. The phase bound is $\|(U_y-Z_y)P\|_2^2\le\tau^2p$, whence

$$
             \|(U_y-Z_y)Q\|_2\le\tau\sqrt p+2\sqrt{2pe}.
$$

Choose phases compatibly on inverse pairs, extending to $D^{-1}$. For self-inverse elements the class means are real so an optimizing sign exists. Use $I$ at the identity.

For the remaining $g$ take a unitary polar factor $Z_g$ of $QU_gQ$ on the image of $Q$. Use adjoints on inverse pairs and self-adjoint polar factors for involutions. If $g\in H\cup H^{-1}$ the compression preserves each block since $U_g$ preserves all joint eigenspaces. Choose the polar factors within blocks in this case. Comparing singular values via $(1-a)^2\le1-a^2$ gives

$$
    \|(U_g-Z_g)Q\|_2\le2\|(I-Q)U_gQ\|_2
           \le2\epsilon\sqrt p+4\sqrt{2pe}.
$$

Transport the blocks and unitaries back by $J$. Comparing $U_gP$ with $U_gJP$ and the transported output with its image by $J$ adds at most $2\sqrt{2pe}$. This proves the one-letter estimate. Telescoping from the right, each suffix of compressed letters acts unitarily on the image of $P$, giving the product estimate. On a local triple one further comparison gives the defect. $\blacksquare$
