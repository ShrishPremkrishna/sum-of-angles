export SOURCE_DATE_EPOCH = 1797897600
export FORCE_SOURCE_DATE = 1

.PHONY: pdf
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build angles.tex
	cp build/angles.pdf paper/angles.pdf
