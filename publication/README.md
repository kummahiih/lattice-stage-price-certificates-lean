# Article files for edition 1

[Journal article](https://certxiv.org/abs/certxiv:2612.00233v1) · [Published PDF](https://certxiv.org/pdf/certxiv:2612.00233v1.pdf) · [BibTeX for this article](https://certxiv.org/cite/certxiv:2612.00233v1.bib) · [Proof revision](https://github.com/kummahiih/lattice-stage-price-certificates-lean/tree/9cc25730768f540dcaecfee4206e2d78d1450c36)

The [repository PDF](price-certificates.pdf) was typeset from [price-certificates.tex](price-certificates.tex) and the [bibliography of cited works](price-certificates.bib). The three predecessor articles are cited at their published editions [2612.00225v2](https://certxiv.org/abs/certxiv:2612.00225v2), [2612.00231v1](https://certxiv.org/abs/certxiv:2612.00231v1) and [2612.00232v1](https://certxiv.org/abs/certxiv:2612.00232v1).

Check the deposited files from this directory with `sha256sum -c SHA256SUMS`. To compile separately, use TeX Live with the packages listed in the preamble, including TikZ, Palatino and Helvetica.

```bash
mkdir -p build
cp price-certificates.tex price-certificates.bib build/
cd build
pdflatex -no-shell-escape -halt-on-error price-certificates.tex
bibtex price-certificates
pdflatex -no-shell-escape -halt-on-error price-certificates.tex
pdflatex -no-shell-escape -halt-on-error price-certificates.tex
```

The [edition-specific claims file](certxiv-v1-claims.json) and [claims.json](claims.json) contain the same 44-item JSON array. Use just one of these files. Paste the complete array with this TeX source. The [claim table](../CLAIMS.md) explains the proof scope. The proof repository root contains the Lean project.
