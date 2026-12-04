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

second:
	cd agda && for f in SecondNaive SecondBad Second2Prod Second2Hom; do \
	  agda --latex --latex-dir=../latex -i . -i ../../../src $$f.lagda.tex || exit 1; done
	python3 agda/split.py latex/SecondNaive.tex
	python3 agda/split.py latex/SecondBad.tex
	python3 agda/render2.py

hsem: hnf
	cd agda && agda --latex --latex-dir=../latex -i . -i ../../../src HSem.lagda.tex
	python3 -c "import re;s=open('latex/HSem.tex').read();b=[x for h,x in re.findall(r'\\\\begin\{code\}(\[hide\])?%\n(.*?)\\\\end\{code\}',s,re.S) if not h];open('code/nfunc.tex','w').write(''.join('\\\\begin{code}%\n'+x+'\\\\end{code}\n' for x in b))"
