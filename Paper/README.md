# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[Manuscript](main.pdf) · [Project overview](../README.md) · [Proof reader](../Pseudo-Proofs/dependencies.html) · [BibTeX](../citation.bib)

The 26 December 2026 draft has 64 pages. PDF page numbers match the printed numbers. Sections that share a page have overlapping ranges below.

## Reading the argument

[Page 2](main.pdf#page=2) gives Assumption 1, Theorem 1 and the comparison with earlier bounds. For a short route through the proof, read the [outline](main.pdf#page=3), the [construction of the two models](main.pdf#page=58) and the [last two pages of the argument](main.pdf#page=62).

| Source | PDF | Main question |
| --- | --- | --- |
| [1. Diameter and generating sets](sections/01-introduction.tex) | [2–3](main.pdf#page=2) | What follows from a polynomial bound for alternating groups? |
| [2. Word length and displacement](sections/02-preliminaries.tex) | [4–8](main.pdf#page=4) | How can one choose generators so that the displacement ball of radius one is the generating set? |
| [3. Local unitary models](sections/03-models.tex) | [8–23](main.pdf#page=8) | How does the size of a displacement ball control the dimension of a local model? |
| [4. Support in classical groups](sections/04-support.tex) | [23–29](main.pdf#page=23) | How can vertex products in a cubic graph recover the labels on its edges? |
| [5. Quotients with soluble kernel](sections/05-sections.tex) | [29–44](main.pdf#page=29) | Which simple factors admit short lifts, and how many can occur? |
| [6. Moments of matrix coefficients](sections/06-moments.tex) | [45–56](main.pdf#page=45) | Why does a commutator nearly fix two components of a vector? |
| [7. The diameter bound](sections/07-diameter.tex) | [56–63](main.pdf#page=56) | How does the first application of the moment bound improve the centralizer estimate needed for the second? |
| [References](references.bib) | [64](main.pdf#page=64) | Which versions of the external results enter the argument? |

[Proposition 3.26](main.pdf#page=23) constructs a model. [Lemma 7.4](main.pdf#page=58) uses it twice at different radii. [Lemmas 7.11 and 7.12](main.pdf#page=62) supply the centralizer estimates needed for the two applications of [Proposition 6.11](main.pdf#page=54). [Lemma 7.14](main.pdf#page=63) gives the lower bound that closes the proof.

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
    --main '6_diameter/5_diameter::thm::diameter' \
    --title 'A Quasipolynomial Diameter Bound for Finite Simple Groups' \
    --title-zh '有限单群的拟多项式直径界' \
    --intro 'This draft uses a polynomial bound for alternating groups. The proof combines local unitary models on displacement balls with estimates for centralizers and matrix coefficients.' \
    --pages ../Paper/pages.json "$@"
}
build_diameter_reader && build_diameter_reader --check
```
