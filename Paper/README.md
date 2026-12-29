# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[252-page manuscript](main.pdf) · [Source](main.tex) · [Outline](overview.tex) · [Section map](PROOF-MAP.md) · [Writing plan](WRITING-PLAN.md) · [Proof sources](../Pseudo-Proofs/README.md)

The manuscript has 25 chapters in seven parts. Section 1.1 states Proposition 1 and Theorem 1 consecutively. The proof of Proposition 1 is in [Section 6.1](chapters/06-diameter.tex), and the proof of Theorem 1 ends in [Section 25.5](chapters/25-bound.tex).

The [proof reader](../Pseudo-Proofs/dependencies.html) uses the [page map](pages.json) for this PDF. The two statements are on [PDF page 11](main.pdf#page=11). Their proofs begin on [page 55](main.pdf#page=55) and [page 239](main.pdf#page=239), respectively. Printed page 1 corresponds to PDF page 11.

## Main result

Write $\Delta(G,S)$ for the undirected Cayley diameter with respect to $S$ and $\Delta(G)$ for its maximum over generating sets.

**Proposition 1 (Thomas and Eberhard).** There is an absolute constant $c$ such that $\Delta(A_n)\le n^c$ for every $n\ge5$.

**Theorem 1.** Let $G$ be a nonabelian finite simple group and $S$ any generating set of $G$. Put $X=\lceil\log |G|\rceil$. Then

$$
\Delta(G,S)\le\Delta(G)\le X^{O(\log\log X)}.
$$

Equivalently, there is an absolute constant $C$ such that

$$
\log\Delta(G,S)\le C\log X\log\log X.
$$

Replacing the factor $\log\log X$ in the second inequality by $1$ gives $\Delta(G,S)\le X^C$, the bound conjectured by Babai.

The proof uses the classification of finite simple groups, the polynomial bound for alternating groups and the results listed in [Appendix B](appendices/b-inputs.tex). The [formal verification note](verification.tex) records the scope of the separate Lean development. Its general result is $\log\Delta(G,S)\le C(\log X)^2$ with classification as an explicit hypothesis. The stronger bound above is proved in the manuscript.

## Reading the proof

The [preface](preface.tex) compares two generating sets of the same group of order 168. [Sections 1.3–1.4](chapters/01-introduction.tex) explain how a short displacement in a quotient yields a short representative in the original metric.

[Chapter 25](chapters/25-bound.tex) lists the six possible transitions. When a passage to a subgroup shrinks the generating set, Chapters [14](chapters/14-entropy.tex) and [15](chapters/15-decreases.tex) bound the cumulative loss using two random products in one fixed model. [Appendix A](appendices/a-exponent.tex) records the changes in radius and center along the iteration.

| Part | Chapters | Subject |
| --- | --- | --- |
| I | [1](chapters/01-introduction.tex) · [2](chapters/02-preliminaries.tex) · [3](chapters/03-models.tex) | Word length and local models |
| II | [4](chapters/04-sections.tex) · [5](chapters/05-moments.tex) · [6](chapters/06-diameter.tex) · [7](chapters/07-traces.tex) | Simple sections and short words |
| III | [8](chapters/08-soluble.tex) · [9](chapters/09-tests.tex) · [10](chapters/10-shifts.tex) | Coefficients and characters |
| IV | [11](chapters/11-scales.tex) · [12](chapters/12-residuals.tex) · [13](chapters/13-states.tex) | Subgroups and displacement |
| V | [14](chapters/14-entropy.tex) · [15](chapters/15-decreases.tex) · [16](chapters/16-orders.tex) · [17](chapters/17-windows.tex) | Entropy and centralizers |
| VI | [18](chapters/18-depth.tex) · [19](chapters/19-clusters.tex) · [20](chapters/20-packing.tex) · [21](chapters/21-common-orbit.tex) | Derived length and conjugation |
| VII | [22](chapters/22-paths.tex) · [23](chapters/23-conjugates.tex) · [24](chapters/24-separation.tex) · [25](chapters/25-bound.tex) | Paths and the diameter bound |

Each of the 92 sections in Chapters 2–25 corresponds to one numbered proof file. The [section map](PROOF-MAP.md) accounts for all 395 mathematical items and lists direct dependencies on earlier chapters. The [indexes](indexes) cover notation, estimates and subjects.

## Building the previews

Run the following command in `Paper/` with GNU Make, pdfLaTeX, BibTeX, latexmk, Python 3.9 or later and Poppler’s `pdfinfo`. The figures use TikZ. The build checks the section map and writes to `build/preview-loglog/`, leaving `main.pdf` and `pages.json` in place.

```sh
make preview
```

| Target | Source | Files in `build/preview-loglog/` |
| --- | --- | --- |
| `manuscript` | [main.tex](main.tex) | `manuscript.pdf` and `pages.json` for the complete paper |
| `outline` | [overview.tex](overview.tex) | `outline.pdf` with one page per part and a supplement |
| `preliminary` | [preliminary.tex](preliminary.tex) | `preliminary.pdf` with Parts I–II and their references |

For a longer excerpt, copy [preliminary.tex](preliminary.tex) under a new name. Set `StopAfterPart` to a number from 1 to 7 and compile the wrapper in a separate output directory. All excerpts omit the appendices, verification note and indexes.

The source comments beginning with `% PP` link each item to a proof file. After moving a statement, proof or section heading, run `python3 proof_map.py` to update [PROOF-MAP.md](PROOF-MAP.md). The [page mapper](page_map.py) checks the printed page of each label against its destination in the PDF and calculates the offset for the front matter.

To build the offline reader, point `PP_SCRIPTS` to the PP skill’s scripts directory and run `make reader PP_SCRIPTS="$PP_SCRIPTS"`. This writes a separate copy of the reader to `build/preview-loglog/reader.html` beside `manuscript.pdf`. Keep the two files together. For the published edition, open the [proof reader](../Pseudo-Proofs/dependencies.html) locally with the two source directories side by side. It embeds the proofs and links to the corresponding pages in `Paper/main.pdf`.
