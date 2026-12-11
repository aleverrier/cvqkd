# Manuscript

*Finite-key security of Gaussian-modulated CVQKD without active symmetrisation* — Anthony Leverrier (Inria Paris, France; 11 December 2026).

- **Compiled PDF:** [`CVQKD_v0_36.pdf`](CVQKD_v0_36.pdf) (34 pages)
- **Main TeX entry:** [`paper.tex`](paper.tex)
- **License:** [CC BY 4.0](../LICENSE-PAPER)

## Rebuilding the PDF

From this directory, run:

```sh
sh build.sh
```

This runs three `pdflatex` passes with `-interaction=nonstopmode -halt-on-error` to produce `paper.pdf` and checks for undefined references or citations.
