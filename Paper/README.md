# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[Manuscript source](main.tex) · [Outline](overview.tex) · [Section map](PROOF-MAP.md) · [Writing plan](WRITING-PLAN.md) · [Proof sources](../Pseudo-Proofs/README.md)

The [313-page manuscript](main.pdf) has 36 chapters in 13 parts. [Section 1.1](main.pdf#page=17) states the known polynomial bound for alternating groups and then Theorem 1 with the fixed exponent $3/2$. The proof ends in [Section 36.4](main.pdf#page=300).

The [offline reader](../Pseudo-Proofs/dependencies.html) links each proof item to the corresponding [printed pages](pages.json). Add 16 to a printed page number to find its position in the PDF. Keep `Paper/` and `Pseudo-Proofs/` side by side for these links to work locally.

## Main result

Write $\Delta(G,S)$ for the undirected Cayley diameter with respect to $S$ and $\Delta(G)$ for its maximum over generating sets.

**Proposition 1 (Thomas and Eberhard).** There is an absolute constant $c$ such that $\Delta(A_n)\le n^c$ for every $n\ge5$.

**Theorem 1.** Let $G$ be a nonabelian finite simple group and $S$ any generating set of $G$. Put $X=\lceil\log |G|\rceil$. Then

$$
\Delta(G,S)\le X^{O((\log X)^{1/2})}.
$$

Equivalently, there is an absolute constant $C$ such that

$$
\log\Delta(G,S)\le C(\log X)^{3/2}.
$$

Replacing the exponent $3/2$ in the second inequality by $1$ gives $\Delta(G,S)\le X^C$, the bound conjectured by Babai.

The proof uses the classification of finite simple groups. [Section 7.1](chapters/07-diameter.tex) derives Proposition 1 from the formalized alternating group estimate. The [formal verification note](verification.tex) describes the separate Lean result, which gives $\log\Delta(G,S)\le C(\log X)^2$ with classification as its only external mathematical hypothesis. The fixed exponent $3/2$ has a manuscript proof only.

## Reading the proof

The [preface](preface.tex) compares two generating sets of a group of order 168. For an overview of the main argument, start with [Sections 1.3–1.4](chapters/01-introduction.tex), then read the [choice of the extremal pair](chapters/25-comparison.tex), the [change of rank level](chapters/28-compression.tex) and the [final iteration](chapters/36-diameter.tex). [Appendix A](appendices/a-exponent.tex) accounts for the exponents and lengths. [Appendix B](appendices/b-inputs.tex) gives the external results and their uses.

| Part | Chapters | Subject |
| --- | --- | --- |
| I | [1](chapters/01-introduction.tex) · [2](chapters/02-preliminaries.tex) · [3](chapters/03-models.tex) · [4](chapters/04-support.tex) | Word length and local models |
| II | [5](chapters/05-sections.tex) · [6](chapters/06-moments.tex) · [7](chapters/07-diameter.tex) | Short lifts and simple factors |
| III | [8](chapters/08-traces.tex) · [9](chapters/09-soluble.tex) · [10](chapters/10-commuting.tex) | Trace gaps and centralizers |
| IV | [11](chapters/11-rank.tex) · [12](chapters/12-small-support.tex) · [13](chapters/13-tests.tex) | Ranks, support and moments |
| V | [14](chapters/14-shifts.tex) · [15](chapters/15-depth.tex) · [16](chapters/16-closures.tex) | Short words in soluble groups |
| VI | [17](chapters/17-extraction.tex) · [18](chapters/18-scales.tex) · [19](chapters/19-sampling.tex) | Commuting samples and measurements |
| VII | [20](chapters/20-phase-recovery.tex) · [21](chapters/21-centralizers.tex) · [22](chapters/22-exclusion.tex) | Phases and centralizers |
| VIII | [23](chapters/23-flags.tex) · [24](chapters/24-lifting.tex) | Invariant flags |
| IX | [25](chapters/25-comparison.tex) · [26](chapters/26-volume.tex) | The extremal group |
| X | [27](chapters/27-rank-levels.tex) · [28](chapters/28-compression.tex) | Ranks under restriction |
| XI | [29](chapters/29-orbit.tex) · [30](chapters/30-growth.tex) | Growth at a polynomial radius |
| XII | [31](chapters/31-selection.tex) · [32](chapters/32-reduced-models.tex) · [33](chapters/33-matching.tex) | Models on one orbit |
| XIII | [34](chapters/34-transfer.tex) · [35](chapters/35-coordinate.tex) · [36](chapters/36-diameter.tex) | The return to the original group |

Each section in Chapters 2–36 corresponds to one of the 143 numbered proof files. The [section map](PROOF-MAP.md) counts the 554 mathematical items by section and lists the earlier chapters each section uses. The [three indexes](indexes) locate notation, estimates and subjects in the manuscript.

## Earlier editions

The [446-page manuscript](archive/446-pages/Paper/main.pdf) assumed a polynomial bound for alternating groups and gave the exponent $3/2+\varepsilon$ for each fixed $\varepsilon>0$. Its [statement](archive/446-pages/Paper/main.pdf#page=17), [proof](archive/446-pages/Paper/main.pdf#page=434), [page map](archive/446-pages/Paper/pages.json) and [offline reader](archive/446-pages/Pseudo-Proofs/dependencies.html) use the numbering of [revision `2da0f8b`](https://github.com/xuda-ye-math/Babai-Diameter/tree/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab).

<details>
<summary>Reading the 148-page article</summary>


The [148-page PDF](archive/148-pages/Paper/main.pdf), [page map](archive/148-pages/Paper/pages.json) and [offline reader](archive/148-pages/Pseudo-Proofs/dependencies.html) are archived together. The reader and source links in this section refer to [revision `e0a7991`](https://github.com/xuda-ye-math/Babai-Diameter/tree/e0a79916a35ac5f5e3c03199328ceeef7ff119f9). Its chapter and page numbers refer to that edition. Printed and physical page numbers coincide.

[Page 2](archive/148-pages/Paper/main.pdf#page=2) gives Assumption 1, Theorem 1 and the comparison with earlier bounds. For a short route through the proof, read the [outline](archive/148-pages/Paper/main.pdf#page=3), the [preliminary estimate](archive/148-pages/Paper/main.pdf#page=56), the [weight assigned to the group order](archive/148-pages/Paper/main.pdf#page=128) and the [proof of Theorem 1](archive/148-pages/Paper/main.pdf#page=147).

| Corresponding chapter | Article pages | Main question |
| --- | --- | --- |
| [1. Diameter and generating sets](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/01-introduction.tex) | [2–3](archive/148-pages/Paper/main.pdf#page=2) | What follows from a polynomial bound for alternating groups? |
| [2. Word length and displacement](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/02-preliminaries.tex) | [4–8](archive/148-pages/Paper/main.pdf#page=4) | How can one choose generators so that the displacement ball of radius one is the generating set? |
| [3. Local unitary models](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/03-models.tex) | [8–23](archive/148-pages/Paper/main.pdf#page=8) | How does the size of a displacement ball control the dimension of a local model? |
| [4. Support in classical groups](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/04-support.tex) | [23–29](archive/148-pages/Paper/main.pdf#page=23) | How can vertex products in a cubic graph recover the labels on its edges? |
| [5. Quotients with soluble kernel](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/05-sections.tex) | [29–44](archive/148-pages/Paper/main.pdf#page=29) | Which simple factors admit short lifts, and how many can occur? |
| [6. Moments of matrix coefficients](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/06-moments.tex) | [45–56](archive/148-pages/Paper/main.pdf#page=45) | Why does a commutator nearly fix two components of a vector? |
| [7. A preliminary diameter bound](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/07-diameter.tex) | [56–64](archive/148-pages/Paper/main.pdf#page=56) | How does the first application of the moment bound improve the centralizer estimate needed for the second? |
| [8. Trace estimates and short centralizer chains](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/08-traces.tex) | [64–73](archive/148-pages/Paper/main.pdf#page=64) | How does a trace gap limit the length of a chain of centralizers? |
| [9. Commuting elements in soluble subgroups](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/09-soluble.tex) | [73–79](archive/148-pages/Paper/main.pdf#page=73) | How many commuting elements can we find among short products? |
| [10. Commuting sets in a short ball](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/10-commuting.tex) | [79–97](archive/148-pages/Paper/main.pdf#page=79) | Why must a large commuting set force a normal subgroup? |
| [11. Compression of small ranks](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/11-rank.tex) | [98–107](archive/148-pages/Paper/main.pdf#page=98) | Which rank bounds survive products of independently chosen conjugates? |
| [12. Short words of small support](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/12-small-support.tex) | [107–115](archive/148-pages/Paper/main.pdf#page=107) | How do a few test elements control a flag? |
| [13. Simple factors of subgroups](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/13-coordinates.tex) | [116–122](archive/148-pages/Paper/main.pdf#page=116) | How do the natural modules and adjoint ranks change under restriction? |
| [14. Matrix coefficients with exceptional differences](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/14-tests.tex) | [122–126](archive/148-pages/Paper/main.pdf#page=122) | How do the moment estimates detect a large centralizer outside a prescribed set? |
| [15. The extremal group for the intermediate bound](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/15-extremum.tex) | [126–132](archive/148-pages/Paper/main.pdf#page=126) | How are the group order and the size of the generating set weighted? |
| [16. Descent through the selected factors](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/16-descent.tex) | [133–143](archive/148-pages/Paper/main.pdf#page=133) | What limits the cumulative loss as ranks decrease? |
| [17. Descent in the group order](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/sections/17-order.tex) | [143–147](archive/148-pages/Paper/main.pdf#page=143) | Why must the sum of the log orders decrease at each step? |
| [References](https://github.com/xuda-ye-math/Babai-Diameter/blob/e0a79916a35ac5f5e3c03199328ceeef7ff119f9/Paper/references.bib) | [148](archive/148-pages/Paper/main.pdf#page=148) | Which versions of the external results enter the argument? |

[Proposition 3.26](archive/148-pages/Paper/main.pdf#page=23) constructs a model. [Lemma 7.5](archive/148-pages/Paper/main.pdf#page=58) uses it twice at different radii. [Lemmas 7.13 and 7.14](archive/148-pages/Paper/main.pdf#page=62) supply the centralizer estimates needed for the two applications of [Proposition 6.11](archive/148-pages/Paper/main.pdf#page=54). [Lemma 7.16](archive/148-pages/Paper/main.pdf#page=63) gives the lower bound that closes the preliminary argument.

For the intermediate estimate, [Lemma 16.12](archive/148-pages/Paper/main.pdf#page=139) gives one step of the descent. [Proposition 16.15](archive/148-pages/Paper/main.pdf#page=142) rules out small initial volume. In the other case [Proposition 16.17](archive/148-pages/Paper/main.pdf#page=143) produces a terminal pair, which [Proposition 17.6](archive/148-pages/Paper/main.pdf#page=147) rules out by summing the decreases in log order.

</details>

## Building the previews

Run the following command in `Paper/` with GNU Make, pdfLaTeX, BibTeX, latexmk, Python 3.9 or later and Poppler’s `pdfinfo`. The figures use TikZ. The build checks the section map and writes to `build/preview-fixed/`, leaving `main.pdf` and `pages.json` in place.

```sh
make preview
```

| Target | Source | Files in `build/preview-fixed/` |
| --- | --- | --- |
| `manuscript` | [main.tex](main.tex) | `manuscript.pdf` and `pages.json` for the complete paper |
| `outline` | [overview.tex](overview.tex) | `outline.pdf` with one page per part and a supplement |
| `preliminary` | [preliminary.tex](preliminary.tex) | `preliminary.pdf` with Parts I–II and their references |

For a longer excerpt, copy [preliminary.tex](preliminary.tex) under a new name. Set `StopAfterPart` to a number from 1 to 13 and compile the wrapper in a separate output directory. All excerpts omit the appendices, verification note and indexes.

The source comments beginning with `% PP` link each item to a proof file. After moving a statement, proof or section heading, run `python3 proof_map.py` to update [PROOF-MAP.md](PROOF-MAP.md). The [page mapper](page_map.py) checks the printed page of each label against its destination in the PDF and calculates the offset for the front matter.

To build the offline reader for this edition, point `PP_SCRIPTS` to the PP skill’s scripts directory and run `make reader PP_SCRIPTS="$PP_SCRIPTS"`. The reader is written to `build/preview-fixed/reader.html` beside `manuscript.pdf`. Keep them together for page links to work. Proposition 1 and Theorem 1 each have links to both the statement and the proof.
