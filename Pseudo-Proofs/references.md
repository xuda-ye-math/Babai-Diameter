---
namespace: references
imports: []
---

# References

The linked versions specify the inputs used in the proof. The entry for the alternating groups also records the status of the cited proof.

---

<a id="references::ref::Wilson"></a>`ref::Wilson`

R. A. Wilson, [*The Finite Simple Groups*](https://doi.org/10.1007/978-1-84800-988-2), Graduate Texts in Mathematics 251, Springer, 2009. We use the classification statement and the descriptions of the classical families in Chapters 1 and 3, including the natural modules, Witt decompositions and the isomorphism between odd-dimensional orthogonal and symplectic groups in even characteristic.

---

<a id="references::ref::NikolovSegal"></a>`ref::NikolovSegal`

N. Nikolov and D. Segal, [*Generators and commutators in finite groups. Abstract quotients of compact groups*](https://arxiv.org/pdf/1102.3037v6#page=9), Propositions 1.18, 1.19 and 1.21, pp. 9–10. We use the bound three on the derived length of the outer automorphism group of a nonabelian finite simple group and commutator width at most one for a nonabelian simple group and two for a quasisimple group.

---

<a id="references::ref::Kohl"></a>`ref::Kohl`

S. Kohl, [*A bound on the order of the outer automorphism group of a finite simple group of given order*](https://stefan-kohl.github.io/preprints/outbound.pdf#page=1), Thm. 1. In particular $|\operatorname{Out}(T)|\ll\log |T|$ for nonabelian finite simple $T$.

---

<a id="references::ref::NikolovPyber"></a>`ref::NikolovPyber`

N. Nikolov and L. Pyber, [*Product decompositions of quasirandom groups and a Jordan type theorem*](https://ems.press/content/serial-article-files/31788#page=2), J. Eur. Math. Soc. **13** (2011), 1063–1077. The paragraph immediately preceding Prop. 2 on p. 1064 records the Landazuri–Seitz estimate for the minimum degree of a nontrivial complex representation of a simple group of Lie type. We need only $\log|T|\ll\log^2(2d)$ for a nontrivial degree $d$ representation.

---

<a id="references::ref::GuralnickMarotiPyber"></a>`ref::GuralnickMarotiPyber`

R. M. Guralnick, A. Maróti and L. Pyber, [*Normalizers of primitive permutation groups*](https://arxiv.org/pdf/1603.00187v2#page=12), Thm. 5.1. For $1\ne N\trianglelefteq H\le S_n$ with $N$ transitive, the product of the orders of the nonabelian composition factors of $H/N$ is less than $n^{\log_2 n}$.

---

<a id="references::ref::DixonMortimer"></a>`ref::DixonMortimer`

J. D. Dixon and B. Mortimer, [*Permutation Groups*](https://doi.org/10.1007/978-1-4612-0731-3), Graduate Texts in Mathematics 163, Springer, 1996, §5.2, Theorems 5.2A and 5.2B. See also the [small-index theorem in the range $4k\le n$, $n\ge10$](https://lemmata.iol.berlin/small-index-subgroups/).

---

<a id="references::ref::LiebeckShalev"></a>`ref::LiebeckShalev`

M. W. Liebeck and A. Shalev, [*Diameters of finite simple groups: sharp bounds and applications*](https://annals.math.princeton.edu/articles/11021), Ann. of Math. **154** (2001), 383–406, Thm. 1.1. If $M$ is a nontrivial normal subset of a nonabelian finite simple group $T$, then $M^j=T$ for $j\ge c\log|T|/\log|M|$ with an absolute constant $c$.

---

<a id="references::ref::PyberSzabo"></a>`ref::PyberSzabo`

L. Pyber and E. Szabó, [*Growth in finite simple groups of Lie type of bounded rank*](https://arxiv.org/pdf/1005.1858v2#page=2), Thm. 2. For a fixed upper bound on Lie rank the diameter is bounded by a fixed power of the logarithm of the group order.

---

<a id="references::ref::EMST"></a>`ref::EMST`

S. Eberhard, E. Maini, L. Sabatini and G. Tracey, [*Diameter bounds for arbitrary finite groups and applications*](https://arxiv.org/pdf/2604.15303v3), version 3. The rank and the parameter $\theta_1$ are specified on pp. 2–3. The proof of Thm. 1.2 on p. 9 quotes Glasby's bound on soluble derived length. We use [Thm. 5.5, p. 18](https://arxiv.org/pdf/2604.15303v3#page=18) on direct products. For a transitive group $G$ of degree $n$, [Cor. 1.5, p. 4](https://arxiv.org/pdf/2604.15303v3#page=4) gives $\Delta(G)\ll n^{32+7\theta_1(G)}$ uniformly. See also [Lem. 7.2 and the proof of Cor. 1.5, p. 22](https://arxiv.org/pdf/2604.15303v3#page=22) for the minimum permutation degrees of composition factors.

---

<a id="references::ref::BHK"></a>`ref::BHK`

M. Bucić, F. He and F. Kučerák, [*Polynomial diameter bounds for alternating and symmetric groups*](https://hexagonmath.org/pdf/2612.04299v2#page=1), Hexagon 2612.04299, version 2, Thm. 1, p. 1. Its [provenance statement](https://hexagonmath.org/2612.04299v2) says the authors have not yet checked the new arguments in detail. The weaker bound in [version 1, Thm. 1, p. 2](https://hexagonmath.org/pdf/2612.04299v1#page=2) gives $\log\Delta(A_n)\ll\log n\log(2+\log\log n)$ instead.

---

<a id="references::ref::ThomasEberhard"></a>`ref::ThomasEberhard`

A. Thomas and S. Eberhard, polynomial diameter for alternating groups. See Eberhard's [account of the argument](https://seaneberhard.com/2026/12/24/new-growth-and-diameter-bounds/) and the [fixed public certificate at revision cbf53a6](https://github.com/seaneberhard/alternating-diameter-lean/blob/cbf53a612b7e1b69a4e7524b0772108b6903a3a3/diameter/Improved/Main.lean#L101-L106). The exponent 18 at this revision is more than sufficient. We use the polynomial conclusion as an external input.

---

<a id="references::ref::LarsenTiep"></a>`ref::LarsenTiep`

M. Larsen and P. H. Tiep, [*Uniform character bounds for finite classical groups*](https://arxiv.org/pdf/2403.09046v1#page=35), Cor. 6.7. For an element of support $s$ in a natural quasisimple classical group of degree $a$, the size of its conjugacy class is at least the group order to the power $s/(3a)$.

---

<a id="references::ref::Burness"></a>`ref::Burness`

T. C. Burness, [*Simple groups, fixed point ratios and applications*](https://seis.bristol.ac.uk/~tb13602/docs/burness_proceedings_3.pdf#page=9), Cor. 2.4 on PDF p. 9. In a finite primitive permutation group whose socle is not a product of alternating groups each nonidentity element fixes at most $4/7$ of the points.

---

<a id="references::ref::Eberhard"></a>`ref::Eberhard`

S. Eberhard, repository for [*Growth from short rotations and spectral restrictions*](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/paper/growth-gap.tex), revision f707bad. See [the local approximation](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/paper/growth-gap.tex#L405-L443) and the [source credits](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/README.md) for the short-series method of Eberhard and Manners. The [two-radius estimate](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/powergap/PowerGap/RatioBetween.lean#L30-L45) is used for comparison only.

---

<a id="references::ref::Gupta"></a>`ref::Gupta`

A. Gupta, [*Log-squared and stretched-exponential one-radius growth gaps for finitely generated groups*](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap), revision 2e68fde. Background on growth gaps and local actions.

---

<a id="references::ref::Luebeck"></a>`ref::Luebeck`

F. Lübeck, [*Small degree representations of finite Chevalley groups in defining characteristic*](https://www.math.rwth-aachen.de/~Frank.Luebeck/preprints/smdegdefchar_v2.pdf), LMS J. Comput. Math. **4** (2001), 135–169, revised preprint of 21 January 2016. See §1 for projective representations, Thms. 2.2 and 2.3 for the tensor product and restriction theorems, §3 for the integral Weyl module and its simple quotient, and Thm. 5.1 with Table 2 for the list of small restricted modules in rank greater than eleven. Use the numbering of the fundamental weights in §6.1.
