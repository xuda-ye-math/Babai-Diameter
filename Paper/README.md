# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[Source](main.tex) · [Outline](overview.tex) · [Section map](PROOF-MAP.md) · [Writing plan](WRITING-PLAN.md) · [Proof sources](../Pseudo-Proofs/README.md) · [247-page manuscript](main.pdf)

The manuscript has 25 chapters in seven parts. [Section 1.1](chapters/01-introduction.tex#L15) states Proposition 1 and Theorem 1 consecutively. Their proofs appear in [Section 6.1](chapters/06-diameter.tex#L9) and [Section 25.5](chapters/25-bound.tex#L275).

The [offline proof reader](../Pseudo-Proofs/dependencies.html) uses the [page map](pages.json) for this PDF. It links the [statements of Proposition 1 and Theorem 1](main.pdf#page=11) to their proofs on [page 55](main.pdf#page=55) and [page 234](main.pdf#page=234), respectively. The [formal verification note](main.pdf#page=238) explains the role of the classification hypothesis in Lean.

## Main result

Write $\Delta(G,S)$ for the undirected Cayley diameter with respect to $S$ and $\Delta(G)$ for its maximum over generating sets.

**Proposition 1 (Thomas and Eberhard).** There is an absolute constant $c$ such that $\Delta(A_n)\le n^c$ for every $n\ge5$.

**Theorem 1.** There is an absolute constant $C>0$ such that for every nonabelian finite simple group $G$ and every generating set $S$, with $X=\lceil\log |G|\rceil$,

$$
\Delta(G,S)\le\Delta(G)\le X^{C\log\log X}.
$$

Equivalently, for all such $G,S$ and with the same $C$,

$$
\log\Delta(G,S)\le C\log X\log\log X.
$$

Replacing the factor $\log\log X$ by $1$ in the second inequality gives the bound conjectured by Babai.

## Formal verification

The [verification note](verification.tex) describes the two [Lean 4.36.0 declarations](../Lean/BabaiDiameter/Main.lean). `BabaiDiameter.LogLog.proposition_one` proves the alternating group bound without a classification hypothesis. `BabaiDiameter.LogLog.theorem_one` proves both forms of Theorem 1 and gives a word for each group element. Its sole external mathematical premise is `TauCeti.ClassificationStatement`, the classification of finite simple groups. The written proof uses classification in Section 25.5. [Appendix B](appendices/b-inputs.tex) lists the results used in the manuscript.

The [full Lean build and global audit](../Lean/Build.log#L8327-L8364) passed. The build compiled 7,998 modules from source, including 1,777 project modules, 6,220 dependency modules and one audit module. Only Mathlib's own 8,713 modules used a compiled cache. The [global audit](../Lean/Verification/GlobalAudit.lean) checked 40 named theorems. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

## Reading the proof

The [preface](preface.tex) compares two generating sets of the same group of order 168. [Sections 1.3–1.4](chapters/01-introduction.tex) explain how a small displacement in a quotient yields a short representative in the original metric.

[Section 25.1](chapters/25-bound.tex#L6) lists five transitions. Growth can occur even at the current radius. The subgroup certificate and centralizer steps can reduce the size of the generating set. Chapters [14](chapters/14-entropy.tex) and [15](chapters/15-decreases.tex) bound their cumulative cost using two random products in one fixed model. [Section 25.3](chapters/25-bound.tex#L145) combines radius, size and width in a single potential. [Appendix A](appendices/a-exponent.tex) gives the parameter comparisons.

| Part | Chapters | Subject |
| --- | --- | --- |
| I | [1](chapters/01-introduction.tex) · [2](chapters/02-preliminaries.tex) · [3](chapters/03-models.tex) | Word length and local models |
| II | [4](chapters/04-sections.tex) · [5](chapters/05-moments.tex) · [6](chapters/06-diameter.tex) · [7](chapters/07-traces.tex) | Simple sections and short words |
| III | [8](chapters/08-soluble.tex) · [9](chapters/09-tests.tex) · [10](chapters/10-shifts.tex) | Coefficients and characters |
| IV | [11](chapters/11-scales.tex) · [12](chapters/12-residuals.tex) · [13](chapters/13-states.tex) | Subgroups and displacement |
| V | [14](chapters/14-entropy.tex) · [15](chapters/15-decreases.tex) · [16](chapters/16-orders.tex) · [17](chapters/17-windows.tex) | Entropy and centralizers |
| VI | [18](chapters/18-depth.tex) · [19](chapters/19-clusters.tex) · [20](chapters/20-packing.tex) · [21](chapters/21-common-orbit.tex) | Derived length and conjugation |
| VII | [22](chapters/22-paths.tex) · [23](chapters/23-conjugates.tex) · [24](chapters/24-separation.tex) · [25](chapters/25-bound.tex) | Paths and the diameter bound |

Each of the 92 sections in Chapters 2–25 corresponds to one numbered proof file. The [section map](PROOF-MAP.md) accounts for all 394 mathematical items and lists direct dependencies on earlier chapters. The [indexes](indexes) cover notation, estimates and subjects.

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

To build the offline reader, point `PP_SCRIPTS` to the PP skill’s scripts directory and run `make reader PP_SCRIPTS="$PP_SCRIPTS"`. This writes a separate copy of the reader to `build/preview-loglog/reader.html` beside `manuscript.pdf`. Keep the two files together. The reader embeds the proof files and links to the statement, proof or displayed equation in the newly built PDF.
