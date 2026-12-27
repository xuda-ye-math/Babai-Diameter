---
namespace: 9_commuting/2_stability
imports:
  - ../1_foundations/1_notation.md
  - 1_diagonal.md
---

# Preserving short centralizers under restriction

All logarithms are natural. We use increasing balls<sup>[balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)</sup> and local unitary models<sup>[model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)</sup>. For a nonempty set $A$, the loss on passing to a nonempty subset $B$ means $\log|A|-\log|B|$.

---

<a id="9_commuting/2_stability::def::scales"></a>`def::scales`

**Definition (Parameters of the short ball).**
Let $k\to\infty$ and let $f\ge\exp(k^{0.41})$. Fix a positive constant $C$ and $0<\alpha\le1$. Write

$$
 \begin{aligned}
 D&=e^k,& v&=k^6,& \rho&=\exp(k^{0.105}),&
 R_{\rm av}&=\exp(k^{0.352}),\\
 m&=f/k^{0.210},& \eta&=\rho^{-1},&
 \Lambda&=\exp(k^{0.102}),& \kappa&=\sqrt{2\alpha}/100,\\
 c_i&=0.345-0.001i,& \epsilon_i&=\exp(-k^{c_i})
              \quad(0\le i\le10).
 \end{aligned}
$$

We use $\epsilon=\epsilon_{10}$. For every fixed $a,b,c>0$ and $i<10$,

$$
        \rho^a k^a\epsilon_i^b=o(\epsilon_{i+1}^c).
$$

This follows by taking logarithms. Constants in asymptotic bounds can depend on $C$ and $\alpha$.

---

<a id="9_commuting/2_stability::as::window"></a>`as::window` << [def::scales](#9_commuting/2_stability::def::scales), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Assumption (Local data on a group $T$).**
Let $(V_t)$ be increasing balls in a finite group $T$. Write $H(t)=\log|V_t|$. Assume

$$
       H(R_{\rm av}^2)\le C f,\qquad H(2v)-H(1)=o(m).
$$

There is a local unitary model $\pi$ on $V_{R_{\rm av}^2}$ of error at most $D^{-100}$ and dimension

$$
            \exp(k^{0.39})\le d\le \min(D^3,f\exp(k^{0.013})).
$$

For each $1\ne w$ in this ball assume

$$
          \operatorname{Re}\operatorname{tr}\pi(w)\le(1-\alpha)d .
$$

In particular $\|\pi(w)-I\|_2\ge\sqrt{2\alpha d}$. All Hilbert–Schmidt norms in this chapter are unnormalized, including those on tensor products.

---

<a id="9_commuting/2_stability::def::stable"></a>`def::stable` << [def::scales](#9_commuting/2_stability::def::scales), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Definition (Stability of short centralizers).**
Call a nonempty commuting set $B\subseteq T$ stable with loss $b>0$ if for every $z\in V_\rho$ that does not centralize $B^{-1}B$, every coset of $C_T(z)$ contains fewer than $e^{-b}|B|$ members of $B$. Either left or right cosets can be used. Indeed $x^{-1}y=yx^{-1}$ for $x,y\in B$. Equivalently every subset $B'\subseteq B$ of loss at most $b$ satisfies

$$
 C_T((B')^{-1}B')\cap V_\rho=C_T(B^{-1}B)\cap V_\rho .
$$

For a subset of loss at most $b'<b$, stability holds with loss $b-b'$, by adding the two losses.

---

<a id="9_commuting/2_stability::lem::restriction"></a>`lem::restriction` << [as::window](#9_commuting/2_stability::as::window), [def::scales](#9_commuting/2_stability::def::scales), [def::stable](#9_commuting/2_stability::def::stable)

**Lemma (A stable subset).**
Assume the local data. Let $A\subseteq V_{\rho/2}$ be pairwise commuting with $M=\log|A|\ge f/k^{0.1}$. Then $A$ contains a subset $B$ with

$$
       \log|B|\ge(1-o(1))M,\qquad
       B\text{ stable with loss } b=M/k^{0.014}.
$$

**Proof.**

1. **Phase records.** By [simultaneous](1_diagonal.md#9_commuting/1_diagonal::lem::simultaneous) take diagonal unitaries $D_x$ within $D^{-25}$ of $\pi(x)$ in operator norm, in one basis for $x\in A$. Let $z_i(x,y)$ be the $i$-th entry of $D_x^*D_y$. Then

   $$
                 \|\pi(x^{-1}y)-D_x^*D_y\|\le3D^{-25}.
   $$

   Start with $B=A$ and only shrink $B$. Join indices $i,l$ when

   $$
             \max_{x,y\in B}|z_i(x,y)-z_l(x,y)|\le D^{-10}.
   $$

   The components $C_i$ containing $i$ can only merge. Within a component these phase differences are at most $dD^{-10}\le D^{-7}$ by paths. Set $R=\lceil e^{2k^{0.013}}k^{10}\rceil$.

   Whenever a component of size at least $R$ contains no previously recorded index, choose one of its indices. Partition the circle into $O(D^{12})$ equal arcs of length at most $D^{-12}$ and classify $D_x$ by the arc of its entry at that index. Retain a largest class and mark the index. Recompute the components and repeat. Each component selected at its time of recording is disjoint from all previously selected components, since an intersection would bring a recorded index into it. The total loss on these operations throughout the proof is

   $$
             O(kd/R)=o(f/k).
   $$

   When these records are complete, we have $|z_i(x,y)-1|\le2D^{-7}$ for $|C_i|\ge R$ and $x,y\in B$.

2. **An increase in the centralizer.** If stability fails, take $B'\subseteq B$ of loss at most $b$ and $w\in V_\rho$ centralizing $(B')^{-1}B'$ but not $B^{-1}B$. Take $x,y\in B$ with $[w,x^{-1}y]\ne1$ and write $W=\pi(w)$. The Hilbert–Schmidt norm of the additive commutator of $W$ with $D_x^*D_y$ differs from $\|\pi([w,x^{-1}y])-I\|_2$ by $O(D^{-25}\sqrt d)$, by multiplication and unitary invariance. All products lie in $V_{4\rho}$. Consequently

   $$
            \sum_{i,l}|W_{il}|^2 |z_i(x,y)-z_l(x,y)|^2\ge\alpha d .
   $$

   Terms with $|W_{il}|<D^{-5}$ contribute at most $4d^2D^{-10}=o(d)$. Terms in a common component, or with both component sizes at least $R$, contribute $O(D^{-14}d)$ in all by unitarity and the records. The remaining pairs thus have total weight $\sum|W_{il}|^2\ge\alpha d/8$. They belong to distinct components with smaller size less than $R$.

   For any $u,u'\in B'$, the same commutator comparison, now in operator norm and using exact commutation in the group, gives

   $$
             |W_{il}|\,|z_i(u,u')-z_l(u,u')|\le 8D^{-25}.
   $$

   Every remaining pair therefore becomes adjacent on replacing $B$ by $B'$.

3. **Counting mergers.** Use the increasing quantity

   $$
                          \sum_i\log\min(2R,|C_i|).
   $$

   Assign the weight of each remaining pair to its endpoint in the smaller old component, breaking ties arbitrarily. The row and column sums of $|W_{il}|^2$ bound the weight received by one index by two. Every receiving index belongs to a component of size less than $R$ whose size at least doubles, even after truncation. Thus the quantity increases by at least $\alpha d(\log 2)/16$.

   Replace $B$ by $B'$ and complete the records again. The quantity is at most $d\log(2R)$, so there are at most $O_\alpha(k^{0.013}+\log k)=o(k^{0.014})$ such replacements. The total loss is $o(f/k)+o(k^{0.014})b=o(M)$. Termination gives the lemma. $\blacksquare$
