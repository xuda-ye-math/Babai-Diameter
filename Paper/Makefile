# Compile in a separate directory. The paginated article and its map are retained.
TEX := build/tex-fixed
OUT := build/preview-fixed
LATEX := latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=$(TEX)

.PHONY: preview manuscript outline preliminary reader check-map

preview: check-map manuscript outline preliminary

check-map:
	python3 proof_map.py --check

$(TEX) $(OUT):
	mkdir -p $@

manuscript: | $(TEX) $(OUT)
	$(LATEX) -jobname=manuscript main.tex
	python3 page_map.py $(TEX) --job manuscript
	cp $(TEX)/manuscript.pdf $(TEX)/pages.json $(OUT)/

outline: | $(TEX) $(OUT)
	$(LATEX) -jobname=outline overview.tex
	cp $(TEX)/outline.pdf $(OUT)/

preliminary: | $(TEX) $(OUT)
	$(LATEX) -jobname=preliminary preliminary.tex
	cp $(TEX)/preliminary.pdf $(OUT)/

# An optional offline reader beside the previews, with its own PDF and page map.
READER = python3 "$(PP_SCRIPTS)/build_reader.py" ../Pseudo-Proofs \
	-o $(OUT)/reader.html --paper manuscript.pdf --pages $(OUT)/pages.json \
	--main '34_diameter/4_diameter::thm::main' --lang en \
	--title 'A Quasipolynomial Diameter Bound for Finite Simple Groups' \
	--title-zh '有限单群的拟多项式直径界' \
	--intro '[Proposition 1](6_diameter/1_record.md\#6_diameter/1_record::prop::alternating) is the polynomial diameter bound for alternating groups due to Thomas and Eberhard. [Theorem 1](34_diameter/4_diameter.md\#34_diameter/4_diameter::thm::main) gives $$\log\Delta(G,S)\le C(\log X)^{3/2}$$ for every nonabelian finite simple group and every generating set, with $$X=\lceil\log|G|\rceil$$. The proof ends in Section 36.4.'

reader: check-map manuscript
	python3 "$(PP_SCRIPTS)/validate_pp.py" ../Pseudo-Proofs --strict-namespace --warn-dense
	$(READER)
	$(READER) --check
