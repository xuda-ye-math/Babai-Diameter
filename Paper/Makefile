# Compile in a separate directory. The paginated article and its map are retained.
TEX := build/tex
OUT := build/preview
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
	--intro 'Theorem 1 gives the uniform diameter bound under the polynomial bound for alternating groups. Page links refer to the 37-chapter manuscript. The proof ends in Section 37.4.'

reader: manuscript
	python3 "$(PP_SCRIPTS)/validate_pp.py" ../Pseudo-Proofs --strict-namespace --warn-dense
	$(READER)
	$(READER) --check
