# Learning a Committee from Partial Rankings

Use pdfLaTeX with BibTeX for `main.tex`. Compile `supplement.tex` separately with pdfLaTeX. Both files use the shared `preamble.tex` and the IJCAI 2027 style. The two figures are drawn with TikZ.

```
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
pdflatex main.tex
pdflatex supplement.tex
pdflatex supplement.tex
```

If line numbers shift between columns after an edit, run pdfLaTeX again until the line references stabilize. The main paper refers to the supplementary sections by letter. Keep the order of sections A–C in sync when editing. The separate supplement archive contains the Lean project.
