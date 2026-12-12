# Building the research note

[PDF](main.pdf) · [LaTeX](main.tex) · [Sections](sections) · [Proof map](../docs/proof-map.md)

The two vector figures are included. To build just the note from the repository root with Tectonic, run

```sh
cd paper
SOURCE_DATE_EPOCH=1797091200 tectonic --keep-logs main.tex
```

In PowerShell set `$env:SOURCE_DATE_EPOCH = "1797091200"` on its own line before invoking `tectonic --keep-logs main.tex`. The first build may download TeX resources. The release used Tectonic 0.17.0 and the timestamp corresponding to 13 December 2026 at midnight in Shanghai. Differences in fonts, the TeX bundle or PDF identifiers can affect byte-level reproducibility.

To regenerate the graphics from the project root, in a disposable Python environment run

```sh
python -m pip install matplotlib==3.10.8 numpy==2.4.3
python scripts/figures.py
```

The release used Python 3.14.3 for figures. The script writes [regions.pdf](figures/regions.pdf), [ray.pdf](figures/ray.pdf) and the [README figure](../docs/regions.svg). Recompile the paper after changing them. The chart boundaries come from the equations in Sections 12 and 14. The rounded crossing labels rely on the [stored brackets](../docs/evidence/certificates.json).

The 17-page PDF links to source lines at tag `v1.0.0`. The references to preprints specify the versions used for equation numbering. For the overlap with prior Lean work, see [the literature record](../docs/literature.md).
