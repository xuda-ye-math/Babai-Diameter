---
namespace: 11_residuals/1_generation
imports:
  - ../1_foundations/1_notation.md
  - ../3_sections/1_setup.md
  - ../5_diameter/1_bounds.md
  - ../5_diameter/2_socle.md
  - ../10_scales/1_parameters.md
---

# The residual and its generators

We use a class of groups for which a small logarithmic order of the simple factors suffices to make the socle accessible. This class will be fixed throughout each instance of the argument.

---

<a id="11_residuals/1_generation::def::residual"></a>`def::residual` << [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Definition (Small factors and the residual).**
Use the given $W$ and let $\mathcal C$ consist of all finite groups whose nonabelian composition factors $T$ satisfy

$$
                     h(T)\le(\log 2) W^{5/2}.
$$

For any finite group $J$ put

$$
 \mathcal P(J)=\bigcap_{\substack{L\triangleleft J\\ J/L\in\mathcal C}}L .
$$

We call $\mathcal P(J)$ the residual of $J$. A group is perfect if it equals its commutator subgroup.

---

<a id="11_residuals/1_generation::lem::functoriality"></a>`lem::functoriality` << [def::residual](#11_residuals/1_generation::def::residual), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Lemma (Images and subgroups).**
The class $\mathcal C$ is closed under subgroups, quotients and extensions. The residual is characteristic, perfect, and satisfies

$$
 J/\mathcal P(J)\in\mathcal C,\qquad
 \mathcal P(\mathcal P(J))=\mathcal P(J),\qquad
 \mathcal P(L)\le\mathcal P(J)\quad(L\le J).
$$

For any homomorphism $\varphi$ on $J$ we have $\varphi(\mathcal P(J))=\mathcal P(\varphi(J))$. In particular $\mathcal P(G)=G$ on the given sequence for sufficiently large indices.

**Proof.**
A subgroup inherits a series by intersection with a composition series. Each new factor embeds in the corresponding old factor. Refinement to a composition series of the subgroup therefore preserves the cutoff, since sections of abelian groups are abelian. For an extension take composition series through the given normal subgroup. This proves extension and quotient closure. In particular every soluble group belongs to $\mathcal C$.

The defining intersection is characteristic. The quotient by it embeds in a finite product of groups in $\mathcal C$, so it belongs to $\mathcal C$. For $D=\mathcal P(J)$ the subgroup $\mathcal P(D)$ is normal in $J$, and $J/\mathcal P(D)$ belongs to the class by extension. Hence $D=\mathcal P(D)$. Its abelianization must be trivial, giving perfectness.

For $L\le J$, the quotient $L/(L\cap D)$ is in the class, giving $\mathcal P(L)\le D$. For a homomorphism, the quotient by $\varphi(D)$ is in the class, giving one inclusion. Pulling back $\mathcal P(\varphi(J))$ gives the other. Finally $G$ is simple with $h(G)\asymp Y$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), so it exceeds the cutoff. $\blacksquare$

---

<a id="11_residuals/1_generation::lem::centralizers"></a>`lem::centralizers` << [def::residual](#11_residuals/1_generation::def::residual)

**Lemma (Removing a centralizer).**
For $D=\mathcal P(H)$ let $N=C_H(D)$ and let $\pi:H\to H/N$ be the quotient map. Then

$$
 D\cap N=Z(D),\qquad N\in\mathcal C,\qquad
 C_{H/N}(\pi D)=1 .
$$

More generally if $D_0\le D$ is perfect, an element $x\in H$ centralizes $D_0$ whenever $\pi x$ centralizes $\pi D_0$.

**Proof.**
We have $N\triangleleft H$ and $N/(D\cap N)$ embeds into $H/D$. Since $D\cap N=Z(D)$ is abelian, [functoriality](#11_residuals/1_generation::lem::functoriality) gives $N\in\mathcal C$. If $[x,D_0]\le N$ then for every $a\in D_0$ the commutator $[x,a]$ also belongs to $D$ by normality. Thus $[x,a]$ is in $Z(D)$. The identity

$$
           [x,ab]=[x,a]\,a[x,b]a^{-1}
$$

makes $a\mapsto[x,a]$ a homomorphism from $D_0$ to $Z(D)$. It is trivial by perfectness. For $D_0=D$ this gives the centralizer assertion. $\blacksquare$

---

<a id="11_residuals/1_generation::lem::automorphisms"></a>`lem::automorphisms` << [5_diameter/2_socle::def::socle](../5_diameter/2_socle.md#5_diameter/2_socle::def::socle), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Restriction to the socle).**
If $\operatorname{Rad}F=1$ and $E=\operatorname{Soc} F$ has $l$ simple direct factors, then

$$
 h(F)\le h(\operatorname{Aut} F)
       \le 2 h(E)+\log(l!).
$$

**Proof.**
By [socle](../5_diameter/2_socle.md#5_diameter/2_socle::def::socle), $C_F(E)=1$. Hence $F$ embeds by inner automorphisms in $\operatorname{Aut} F$.

Since $E$ is characteristic there is a restriction homomorphism to $\operatorname{Aut} E$. If an automorphism $\alpha$ fixes $E$ pointwise then $\alpha(x)$ and $x$ act identically on $E$ for each $x\in F$, by applying $\alpha$ to all $xex^{-1}$ with $e\in E$. Thus $\alpha(x)=x$ and the restriction map is injective.

Every automorphism of $E$ permutes the simple factors. The kernel of this permutation action has order $\prod_i|\operatorname{Aut}T_i|$.

For a nonabelian simple group $T$, [Kohl](../references.md#references::ref::Kohl) gives $|\operatorname{Aut} T|\le |T|^2$. The image of the action has order at most $l!$, proving the bound. $\blacksquare$

---

<a id="11_residuals/1_generation::lem::generation"></a>`lem::generation` << [def::residual](#11_residuals/1_generation::def::residual), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [5_diameter/2_socle::def::socle](../5_diameter/2_socle.md#5_diameter/2_socle::def::socle), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Lemma (Short generators of the residual).**
Fix an integer $c\ge1$. Let $U$ be any group with $h(U)\le Y^c$, equipped with a symmetric generating set containing $1$. Put

$$
 D=\mathcal P(U),\qquad
 F=(U/D)/\operatorname{Rad}(U/D),\qquad E=\operatorname{Soc}F .
$$

Then $D$ has generators of length $Y^{O_c(1)}$ in $U$. Moreover every element of $E$ lifts to an element of $U$ of length $Y^{O_c(1)}$. These bounds hold also for $U\in\mathcal C$, when $D=1$.

**Proof.**
Apply [base](../5_diameter/2_socle.md#5_diameter/2_socle::lem::base) to $U\to F$ with $Z=Y^c$. By [functoriality](#11_residuals/1_generation::lem::functoriality), $D$ is perfect. The subgroup $U_1$ returned by the lemma contains $D$, has generators of length $Y^{O_c(1)}$, and maps onto $E$.

Each simple factor $T$ of $E$ belongs to $\mathcal C$ by [functoriality](#11_residuals/1_generation::lem::functoriality). Thus [power](../5_diameter/1_bounds.md#5_diameter/1_bounds::lem::power) gives

$$
 \log\Delta(T)\ll h(T)^{.35}\ll W^{7/8}=o(W).
$$

The number of factors and their maximum rank are $O(Y^c)$, so [product](../5_diameter/1_bounds.md#5_diameter/1_bounds::lem::product) gives $\Delta(E)\le Y^{O_c(1)}$ for $E\ne1$. In the trivial case use the empty word. In particular the images of the chosen generators of $U_1$ reach every value in that many steps. This proves the lifting bound.

Write $V=\ker(U_1\to E)$. By [schreier](../5_diameter/2_socle.md#5_diameter/2_socle::lem::schreier), $V$ also has generators of length $Y^{O_c(1)}$ measured in the original letters. Now $D\le V$ and $V/D$ embeds in $\operatorname{Rad}(U/D)$, hence is soluble. By part 1 of [derived_words](../3_sections/1_setup.md#3_sections/1_setup::lem::derived_words) it has derived length at most $t=3cW+12$, including the trivial case.

Perfectness gives $V^{(t)}=D$. The same lemma applied in $V$ with $Z=Y^c$ produces generators of $D$ of length $O(Y^c4^t)$ in the fixed generating set of $V$. This is polynomial in $Y$, so converting back to the original letters preserves the stated bound. $\blacksquare$
