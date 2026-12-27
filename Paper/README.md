# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[Manuscript](main.pdf) · [Project overview](../README.md) · [Proof reader](../Pseudo-Proofs/dependencies.html) · [BibTeX](../citation.bib)

The 27 December 2026 draft has 148 pages. PDF page numbers match the printed numbers. Sections that share a page have overlapping ranges below.

## Reading the argument

[Page 2](main.pdf#page=2) gives Assumption 1, Theorem 1 and the comparison with earlier bounds. For a short route through the proof, read the [outline](main.pdf#page=3), the [preliminary estimate](main.pdf#page=56), the [weight assigned to the group order](main.pdf#page=128) and the [proof of Theorem 1](main.pdf#page=147).

| Source | PDF | Main question |
| --- | --- | --- |
| [1. Diameter and generating sets](sections/01-introduction.tex) | [2–3](main.pdf#page=2) | What follows from a polynomial bound for alternating groups? |
| [2. Word length and displacement](sections/02-preliminaries.tex) | [4–8](main.pdf#page=4) | How can one choose generators so that the displacement ball of radius one is the generating set? |
| [3. Local unitary models](sections/03-models.tex) | [8–23](main.pdf#page=8) | How does the size of a displacement ball control the dimension of a local model? |
| [4. Support in classical groups](sections/04-support.tex) | [23–29](main.pdf#page=23) | How can vertex products in a cubic graph recover the labels on its edges? |
| [5. Quotients with soluble kernel](sections/05-sections.tex) | [29–44](main.pdf#page=29) | Which simple factors admit short lifts, and how many can occur? |
| [6. Moments of matrix coefficients](sections/06-moments.tex) | [45–56](main.pdf#page=45) | Why does a commutator nearly fix two components of a vector? |
| [7. A preliminary diameter bound](sections/07-diameter.tex) | [56–64](main.pdf#page=56) | How does the first application of the moment bound improve the centralizer estimate needed for the second? |
| [8. Trace estimates and short centralizer chains](sections/08-traces.tex) | [64–73](main.pdf#page=64) | How does a trace gap limit the length of a chain of centralizers? |
| [9. Commuting elements in soluble subgroups](sections/09-soluble.tex) | [73–79](main.pdf#page=73) | How many commuting elements can we find among short products? |
| [10. Commuting sets in a short ball](sections/10-commuting.tex) | [79–97](main.pdf#page=79) | Why must a large commuting set force a normal subgroup? |
| [11. Compression of small ranks](sections/11-rank.tex) | [98–107](main.pdf#page=98) | Which rank bounds survive products of independently chosen conjugates? |
| [12. Short words of small support](sections/12-small-support.tex) | [107–115](main.pdf#page=107) | How do a few test elements control a flag? |
| [13. Simple factors of subgroups](sections/13-coordinates.tex) | [116–122](main.pdf#page=116) | How do the natural modules and adjoint ranks change under restriction? |
| [14. Matrix coefficients with exceptional differences](sections/14-tests.tex) | [122–126](main.pdf#page=122) | How do the moment estimates detect a large centralizer outside a prescribed set? |
| [15. The extremal group for the sharper bound](sections/15-extremum.tex) | [126–132](main.pdf#page=126) | How are the group order and the size of the generating set weighted? |
| [16. Descent through the selected factors](sections/16-descent.tex) | [133–143](main.pdf#page=133) | What limits the cumulative loss as ranks decrease? |
| [17. Descent in the group order](sections/17-order.tex) | [143–147](main.pdf#page=143) | Why must the sum of the log orders decrease at each step? |
| [References](references.bib) | [148](main.pdf#page=148) | Which versions of the external results enter the argument? |

[Proposition 3.26](main.pdf#page=23) constructs a model. [Lemma 7.5](main.pdf#page=58) uses it twice at different radii. [Lemmas 7.13 and 7.14](main.pdf#page=62) supply the centralizer estimates needed for the two applications of [Proposition 6.11](main.pdf#page=54). [Lemma 7.16](main.pdf#page=63) gives the lower bound that closes the preliminary argument.

For the sharper estimate, [Lemma 16.12](main.pdf#page=139) gives one step of the descent. [Proposition 16.15](main.pdf#page=142) rules out small initial volume. In the other case [Proposition 16.17](main.pdf#page=143) produces a terminal pair, which [Proposition 17.6](main.pdf#page=147) rules out by summing the decreases in log order.

## Building the PDF

Use pdfLaTeX, BibTeX and latexmk with the packages listed in the [preamble](preamble.tex). The [figures](figures) are drawn in TeX. Run the commands below from this directory. The [page map script](page_map.py) uses Python 3 and Poppler's `pdfinfo` to check the PDF before it is copied next to [main.tex](main.tex).

```sh
build="$(mktemp -d)"
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir="$build" main.tex &&
  python3 page_map.py "$build" &&
  cp "$build/main.pdf" main.pdf
```

The comments beginning with `% PP` in the section files connect the manuscript to the [proof outline](../Pseudo-Proofs/README.md). The script compares the labels in `main.aux` with destinations in the PDF and writes [pages.json](pages.json). After repagination, update the page ranges here and the links in the project overview.

## Updating the offline reader

The reader works without a local installation of the PP tools. To rebuild it after editing the proof text or page map, set `pp_scripts` to the scripts directory of the PP skill, then run the following from this directory.

```sh
cd ../Pseudo-Proofs
python3 "$pp_scripts/validate_pp.py" . --strict-namespace --warn-dense
build_diameter_reader() {
  python3 "$pp_scripts/build_reader.py" . \
    --main '16_diameter/3_diameter::thm::main' --lang en \
    --title 'A Quasipolynomial Diameter Bound for Finite Simple Groups' \
    --title-zh '有限单群的拟多项式直径界' \
    --intro 'This draft assumes polynomial diameter for alternating groups. Chapters 1–6 prove the preliminary bound. Chapters 7–16 sharpen the exponent by tracking the ranks of short products and the orders of simple sections.' \
    --pages ../Paper/pages.json "$@"
}
build_diameter_reader && build_diameter_reader --check
```
