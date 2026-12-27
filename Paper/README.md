# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[446-page manuscript](main.pdf) · [Project overview](../README.md) · [Proof reader](../Pseudo-Proofs/dependencies.html) · [Writing plan](WRITING-PLAN.md) · [Section map](PROOF-MAP.md) · [BibTeX](../citation.bib)

The [working manuscript](main.tex) has 37 chapters in 13 parts. Its [Theorem 1](chapters/01-introduction.tex) gives the uniform diameter bound below. The [page map](pages.json) and [reader](../Pseudo-Proofs/dependencies.html) link to the [statement on PDF page 17](main.pdf#page=17) and the [proof on PDF page 434](main.pdf#page=434). Printed page 1 follows 16 pages of front matter.

## Main result and reading paths

Let $G$ be a nonabelian finite simple group, $S$ any generating set and $X=\lceil\log|G|\rceil$. Write $\Delta(G,S)$ for the undirected Cayley diameter. Assume a polynomial bound in $n$ on the diameter of $A_n$ for all generating sets and all $n\ge5$. Theorem 1 states that for each fixed $\varepsilon>0$ there is a constant $C_\varepsilon$ independent of $G$ and $S$ such that

$$
\log\Delta(G,S)\le C_\varepsilon(\log X)^{3/2+\varepsilon}.
$$

The [proof in Section 37.4](chapters/37-diameter.tex) gives the uniform form in the first row. The constant can depend on $\varepsilon$. The argument leaves the endpoint $\varepsilon=0$ open.

| Diameter bound | Reading path | Proof |
| --- | --- | --- |
| $X^{(\log X)^{1/2+o(1)}}$ | Parts I–II including [Section 7.6](chapters/07-diameter.tex), selected results from Parts III–IV, then [Parts VI–XIII](extensions.tex) | [Theorem 1](chapters/01-introduction.tex), completed in [Chapter 37](chapters/37-diameter.tex) |
| $X^{O(\log X/\log\log X)}$ | Parts I–V | [Proposition 1.1](chapters/01-introduction.tex), completed in [Section 17.3](chapters/17-order.tex) |
| $X^{O(\log X)}$ | Parts I–II | [Proposition 7.1 and Section 7.5](chapters/07-diameter.tex) |

The proof of Theorem 1 uses the [polynomial cost of small sections](../Pseudo-Proofs/14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections) after the preliminary bound. It is independent of the descent in Part V. [Appendix A](appendices/a-exponent.tex) collects the contributions to the exponent and the length estimates on the return.

The [Lean development](../Lean/BabaiDiameter/Main.lean) proves the preliminary bound under the classification of finite simple groups and [derives the alternating group input](../Lean/BabaiDiameter/Alternating.lean). The stronger two estimates have manuscript proofs only. See the [formal verification note](verification.tex).

## The working manuscript

The [preface](preface.tex) compares two word metrics on a group of order 168. The [introduction](chapters/01-introduction.tex) describes the two descents. The [external results](appendices/b-inputs.tex) and the [indexes of notation, estimates and subjects](indexes) give the points of use of the main estimates.

The [compact outline](overview.tex) reads the same chapter files and uses the same section numbering. The [section map](PROOF-MAP.md) matches the 215 numbered proof files to the manuscript and identifies the results used in Theorem 1.

| Part | Chapters | Scope |
| --- | --- | --- |
| I | [1](chapters/01-introduction.tex)–[4](chapters/04-support.tex) | Word length and local models |
| II | [5](chapters/05-sections.tex)–[7](chapters/07-diameter.tex) | Short lifts, the preliminary bound and the cost of small sections |
| III | [8](chapters/08-traces.tex)–[10](chapters/10-commuting.tex) | Centralizers and commuting sets |
| IV | [11](chapters/11-rank.tex)–[14](chapters/14-tests.tex) | Ranks, coordinates and moments |
| V | [15](chapters/15-extremum.tex)–[17](chapters/17-order.tex) | The intermediate diameter bound |
| VI | [18](chapters/18-shifts.tex)–[20](chapters/20-nilpotent.tex) | Short words in soluble groups |
| VII | [21](chapters/21-rectangles.tex)–[22](chapters/22-normal-closures.tex) | Rectangles and normal closures |
| VIII | [23](chapters/23-centralizer-tests.tex)–[25](chapters/25-phase-recovery.tex) | Centralizers, phases and columns |
| IX | [26](chapters/26-volume.tex)–[27](chapters/27-flags.tex) | Subgroup volume and invariant flags |
| X | [28](chapters/28-comparison.tex)–[30](chapters/30-compression.tex) | The extremal group and rank descent |
| XI | [31](chapters/31-small-volume.tex)–[32](chapters/32-selection.tex) | Small volume and spectral selection |
| XII | [33](chapters/33-soluble-subsets.tex)–[35](chapters/35-coordinate.tex) | Reduced models and one coordinate |
| XIII | [36](chapters/36-growth.tex)–[37](chapters/37-diameter.tex) | Growth and the final iteration |

## Reading the 148-page article

The [148-page PDF](archive/148-pages/Paper/main.pdf), [page map](archive/148-pages/Paper/pages.json) and [offline reader](archive/148-pages/Pseudo-Proofs/dependencies.html) are archived together. The reader uses the 16 proof chapters from revision `e0a7991`. This section refers to that PDF. Its printed and physical page numbers coincide. Theorem 1 of that article is Proposition 1.1 of the working manuscript. The source links point to the corresponding chapters of the reorganized manuscript. The first lemma of the old Section 15.1 now appears in [Section 7.6](chapters/07-diameter.tex).

[Page 2](archive/148-pages/Paper/main.pdf#page=2) gives Assumption 1, Theorem 1 and the comparison with earlier bounds. For a short route through the proof, read the [outline](archive/148-pages/Paper/main.pdf#page=3), the [preliminary estimate](archive/148-pages/Paper/main.pdf#page=56), the [weight assigned to the group order](archive/148-pages/Paper/main.pdf#page=128) and the [proof of Theorem 1](archive/148-pages/Paper/main.pdf#page=147).

| Corresponding chapter | Article pages | Main question |
| --- | --- | --- |
| [1. Diameter and generating sets](chapters/01-introduction.tex) | [2–3](archive/148-pages/Paper/main.pdf#page=2) | What follows from a polynomial bound for alternating groups? |
| [2. Word length and displacement](chapters/02-preliminaries.tex) | [4–8](archive/148-pages/Paper/main.pdf#page=4) | How can one choose generators so that the displacement ball of radius one is the generating set? |
| [3. Local unitary models](chapters/03-models.tex) | [8–23](archive/148-pages/Paper/main.pdf#page=8) | How does the size of a displacement ball control the dimension of a local model? |
| [4. Support in classical groups](chapters/04-support.tex) | [23–29](archive/148-pages/Paper/main.pdf#page=23) | How can vertex products in a cubic graph recover the labels on its edges? |
| [5. Quotients with soluble kernel](chapters/05-sections.tex) | [29–44](archive/148-pages/Paper/main.pdf#page=29) | Which simple factors admit short lifts, and how many can occur? |
| [6. Moments of matrix coefficients](chapters/06-moments.tex) | [45–56](archive/148-pages/Paper/main.pdf#page=45) | Why does a commutator nearly fix two components of a vector? |
| [7. A preliminary diameter bound](chapters/07-diameter.tex) | [56–64](archive/148-pages/Paper/main.pdf#page=56) | How does the first application of the moment bound improve the centralizer estimate needed for the second? |
| [8. Trace estimates and short centralizer chains](chapters/08-traces.tex) | [64–73](archive/148-pages/Paper/main.pdf#page=64) | How does a trace gap limit the length of a chain of centralizers? |
| [9. Commuting elements in soluble subgroups](chapters/09-soluble.tex) | [73–79](archive/148-pages/Paper/main.pdf#page=73) | How many commuting elements can we find among short products? |
| [10. Commuting sets in a short ball](chapters/10-commuting.tex) | [79–97](archive/148-pages/Paper/main.pdf#page=79) | Why must a large commuting set force a normal subgroup? |
| [11. Compression of small ranks](chapters/11-rank.tex) | [98–107](archive/148-pages/Paper/main.pdf#page=98) | Which rank bounds survive products of independently chosen conjugates? |
| [12. Short words of small support](chapters/12-small-support.tex) | [107–115](archive/148-pages/Paper/main.pdf#page=107) | How do a few test elements control a flag? |
| [13. Simple factors of subgroups](chapters/13-coordinates.tex) | [116–122](archive/148-pages/Paper/main.pdf#page=116) | How do the natural modules and adjoint ranks change under restriction? |
| [14. Matrix coefficients with exceptional differences](chapters/14-tests.tex) | [122–126](archive/148-pages/Paper/main.pdf#page=122) | How do the moment estimates detect a large centralizer outside a prescribed set? |
| [15. The extremal group for the intermediate bound](chapters/15-extremum.tex) | [126–132](archive/148-pages/Paper/main.pdf#page=126) | How are the group order and the size of the generating set weighted? |
| [16. Descent through the selected factors](chapters/16-descent.tex) | [133–143](archive/148-pages/Paper/main.pdf#page=133) | What limits the cumulative loss as ranks decrease? |
| [17. Descent in the group order](chapters/17-order.tex) | [143–147](archive/148-pages/Paper/main.pdf#page=143) | Why must the sum of the log orders decrease at each step? |
| [References](references.bib) | [148](archive/148-pages/Paper/main.pdf#page=148) | Which versions of the external results enter the argument? |

[Proposition 3.26](archive/148-pages/Paper/main.pdf#page=23) constructs a model. [Lemma 7.5](archive/148-pages/Paper/main.pdf#page=58) uses it twice at different radii. [Lemmas 7.13 and 7.14](archive/148-pages/Paper/main.pdf#page=62) supply the centralizer estimates needed for the two applications of [Proposition 6.11](archive/148-pages/Paper/main.pdf#page=54). [Lemma 7.16](archive/148-pages/Paper/main.pdf#page=63) gives the lower bound that closes the preliminary argument.

For the intermediate estimate, [Lemma 16.12](archive/148-pages/Paper/main.pdf#page=139) gives one step of the descent. [Proposition 16.15](archive/148-pages/Paper/main.pdf#page=142) rules out small initial volume. In the other case [Proposition 16.17](archive/148-pages/Paper/main.pdf#page=143) produces a terminal pair, which [Proposition 17.6](archive/148-pages/Paper/main.pdf#page=147) rules out by summing the decreases in log order.

## Building the previews

Run these commands from this directory with GNU Make, pdfLaTeX, BibTeX, latexmk, Python 3 and Poppler’s `pdfinfo`. All figures use TikZ. The command checks the [section map](PROOF-MAP.md) for stale links and builds all three copies. The previews go to `build/preview/`. The original PDF and page map stay in place.

```sh
make preview
```

| Make target | Entry file | Output |
| --- | --- | --- |
| `manuscript` | [main.tex](main.tex) | `manuscript.pdf` and `pages.json` for all 37 chapters, appendices and indexes |
| `outline` | [overview.tex](overview.tex) | `outline.pdf` with a page for each part |
| `preliminary` | [preliminary.tex](preliminary.tex) | `preliminary.pdf` for Parts I–II and their references |

For a different prefix, copy [preliminary.tex](preliminary.tex) under a new name, change `StopAfterPart` to an integer from 1 to 13 and compile the wrapper in a separate output directory. A prefix ends with the references and omits the appendices and indexes. The [shared preamble](preamble.tex), [chapter layout](layout.tex) and [outline layout](outline.tex) work without importing any part of the Graph Isomorphism project.

The [page map](page_map.py) compares LaTeX labels with named PDF destinations and calculates the front matter offset. Comments beginning with `% PP` identify the source file and item of each statement or proof. The three diameter bounds have separate links to their statements and proofs. After editing headings or proof assignments, run `python3 proof_map.py` to regenerate the [section map](PROOF-MAP.md).

To build a separate offline reader for the new pagination, set `PP_SCRIPTS` to the scripts directory of the PP skill. Run `make reader PP_SCRIPTS="$PP_SCRIPTS"`. The reader is written to `build/preview/reader.html` next to `manuscript.pdf` and checked against the current proof sources.
