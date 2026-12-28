---
namespace: 28_start/2_chains
imports:
  - 1_data.md
  - ../6_diameter/2_socle.md
  - ../7_local/3_chains.md
  - ../8_soluble/4_visible.md
  - ../25_comparison/4_restriction.md
  - ../25_comparison/9_classes.md
---

# Two bounds on centralizer chains

The action on all large factors admits a perfect subgroup with short generators. Nestedness of these subgroups will let us count transfers by an ordinary centralizer chain in $G$. For tests within a single action we can instead use one centralizer quotient.

---

<a id="28_start/2_chains::lem::records"></a>`lem::records` << [28_start/1_data::def::action](1_data.md#28_start/1_data::def::action), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates)

**Lemma (Recording small factors).**
For any auxiliary set $Y$ of $H$, within $Y^{Q^{1/5}}$ the image under $q_H$ of any nonempty fiber of $\alpha_H$ has log size at most $K^{1.2}$. If $A^+(H)=1$, then $h(q_H H)\le K^{1.2}$.

**Proof.**
Let $I$ be the union of orbits on small factors visible in the sense of [coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates). Every element of their product lifts over the radical in $Y^Q$ by [visible](../6_diameter/2_socle.md#6_diameter/2_socle::lem::visible). Take $s=X^{120}Q$ in the original word metric. The model of [parent](1_data.md#28_start/1_data::lem::parent) extends to radius $sX^{300}$. By [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size), with $l=\log(2d_+)$,

$$
      \log(|I|!)+\sum_{i\in I}h(T_i)
                   \ll l^2\log(2+l)=O(K^{1.05}\log K).
$$

Record the permutation on $I$ and all isomorphisms there. For fixed destinations each source has at most $|T_i|\,|\operatorname{Out}(T_i)|$ possibilities. By [Kohl](../references.md#references::ref::Kohl) this adds at most $O(\sum_{i\in I}h(T_i))$ in the logarithm.

If two words with the same records and the same action on the large factors have left difference $z$ with $q_H(z)\ne1$, some $c\in\mathcal C$ has $q_H([z,c])\ne1$ by [socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle). This socle element has a lift of length at most

$$
                  4Q^{1/5}+2Q^{1/10}<Q^{1/4}
$$

and is supported only on small factors outside $I$. This contradicts visibility. In the absence of large factors, every coordinate is visible by $\mathcal C$, so the records determine the full radical quotient action, which is faithful. The cost in either case is at most $K^{1.2}$. $\blacksquare$

---

<a id="28_start/2_chains::lem::chains"></a>`lem::chains` << [28_start/1_data::def::action](1_data.md#28_start/1_data::def::action), [28_start/1_data::def::trial](1_data.md#28_start/1_data::def::trial), [25_comparison/9_classes::def::setup](../25_comparison/9_classes.md#25_comparison/9_classes::def::setup)

**Lemma (Tests and transfers).**
Use the trace gap $\gamma$ and dimension $d_+$ of the original model and write $n=\lceil 10^6\gamma^{-2}K\rceil$.

1. For any auxiliary set $Y$ of $H$, in $\alpha_H(H)$ a chain of intersections with centralizers of individual elements, starting with any subset, has fewer than $n$ strict drops when tests and witnesses of strict drops all lift in $Y^Q$.
2. In a descending sequence of subgroups with current pairs, the number of transfers is $O(\log(2d_+))=O(K^{.525})$. Changes of generators within the same subgroup are allowed.

**Proof.**

1. **Testing in a quotient.** For every auxiliary generating set the model from [parent](1_data.md#28_start/1_data::lem::parent) restricts to $Y^{Q^{10}}$ since $X^{120}Q^{10}<X^{A_*}$. Apply part 3 of [all_large](../25_comparison/9_classes.md#25_comparison/9_classes::lem::all_large).

2. **Counting in the original group.** Write $P=P^+(H)$ for the current pair. For a transfer $H\to H'$ with witness $x$, the elements $[x,y]$ for $y\in Y'$ have $Y$-length at most $2Q^{1/4}+2e(.24)<Q^4$. They centralize $P$ by part 2 of [all_large](../25_comparison/9_classes.md#25_comparison/9_classes::lem::all_large). As $C_H(P)$ is normal, $[x,H']\le C_H(P)$.

   By [nesting](../25_comparison/4_restriction.md#25_comparison/4_restriction::lem::nesting), $P'=P^+(H')\le P$, so $[x,P']\le Z(P)$. Thus $a\mapsto[a,x]$ on $P'$ is a homomorphism into $Z(P)$ by $[ab,x]=a[b,x]a^{-1}[a,x]$. Perfectness gives $[x,P']=1$.

   Since $\alpha_H(x)\ne1$, some generator of $P$ in $Y^{Q^3}$ from part 1 of [all_large](../25_comparison/9_classes.md#25_comparison/9_classes::lem::all_large) fails to commute with $x$. It commutes with every earlier witness by nesting. This gives a strict drop at every transfer in a chain of ordinary centralizers with tests and strict witnesses of $S$-length at most $r=X^{120}Q^4$.

   Use [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) with $u=v=r$ and $m_0=\lceil10^4\gamma^{-2}\log(2d_+)\rceil$. We have $100X^{-1000}\le\gamma$ and $10(1+m_0)r\le X^{A_*}$, so there are fewer than $m_0$ transfers. $\blacksquare$
