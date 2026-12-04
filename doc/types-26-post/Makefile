.PHONY: main

main:
	pdflatex main.tex
	bibtex main.aux
	pdflatex main.tex
	pdflatex main.tex

agda:
	agda --latex --latex-dir=. code.lagda

alpha:
	cd agda && agda --latex --latex-dir=../latex -i . -i ../../../src Alpha.lagda.tex
	cp latex/Alpha.tex code/alpha.tex

hnf:
	cd agda && agda --latex --latex-dir=../latex -i . -i ../../../src HNf.lagda.tex
	cp latex/HNf.tex code/nfnaive.tex

hhom: hnf
	cd agda && agda --latex --latex-dir=../latex -i . -i ../../../src HHom.lagda.tex
	cp latex/HHom.tex code/hhom.tex

nogo:
	cd agda && agda --latex --latex-dir=../latex -i . -i ../../../src NoGo.lagda.tex
	python3 agda/split.py latex/NoGo.tex
