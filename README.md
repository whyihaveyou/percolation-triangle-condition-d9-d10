# The triangle condition for nearest-neighbour percolation in dimensions nine and ten

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25329709.svg)](https://doi.org/10.5281/zenodo.25329709)

**Manuscript dated 17 December 2026.** Author: Zhongpu Qiu (Beijing Normal University; Shanghai Artificial Intelligence Laboratory).

The compiled manuscript is [`triangle-paper/main.pdf`](triangle-paper/main.pdf).

## Main result

For ordinary nearest-neighbour Bernoulli bond percolation on `Z^d`:

| d  | upper bound on `p_c` | upper bound on the critical triangle diagram |
|----|----------------------|----------------------------------------------|
| 9  | 0.0599852            | 1.39525                                      |
| 10 | 0.053325             | 1.30364                                      |

Hence the triangle condition holds in `d = 9, 10`. By the theorems of Aizenman–Newman and Barsky–Aizenman, the critical exponents take their mean-field values `γ = β = 1`, `δ = 2`, and all clusters are finite at `p_c`. Together with Fitzner–van der Hofstad (`d ≥ 11`), mean-field behaviour holds for every `d ≥ 9`. Dimensions 7 and 8 remain open.

The proof is computer-assisted:

1. A window criterion (Theorem 1.1) reduces the problem to bounding the shifted triangle diagram `U_p = τ_p^{*3}(e_1)` on an explicit subcritical window `[1/(2d-1), P]`. A differential inequality for the susceptibility then places `p_c` inside the window.
2. A bootstrap argument controls `U_p` on the window. It uses an expansion in first eligible pivotal bonds, positive majorants for the coefficients, a signed moment test in Fourier space and a strict improvement of finitely many spatial bounds.
3. Conditioning on the bonds away from the origin sharpens the bound on the ordinary triangle diagram.

Every numerical inequality is a comparison between exact rationals. Table 5 of the manuscript lists the smallest margins. In dimension nine several of them are of order `10^-5` or below.

## Contents

- `triangle-paper/` — LaTeX sources (`main.tex` is the entry file; each section and appendix is a separate `.tex` file), the compiled PDF, figures and the scripts cited in the main text:
  - `check.py` — seed certificates (Section 3) → `certificates.json`
  - `prefix.py` — 16-step prefix bounds (Section 4) → `prefix.json`
  - `paired.py`, `pair_inputs.py` — the signed moment test (Section 9, Table 6) → `paired.json`, `pair_inputs.json`
  - `first_edge.py` — first-edge conditioning constants (Section 7, Step 3) → `first_edge.json`
  - `star_check.py` — exhaustive test of the incident-bond inequality on all labelled simple graphs with 2–5 vertices → `star_check.json`
  - `verify_interfaces.py` — consistency of the rounded tables
  - `replay.py` — reruns the scripts above in a temporary directory and compares every output byte for byte with the archived JSON
  - `figures/make_figures.py` — regenerates Figure 2
  - `supplement.html` — technical companion (in Chinese) with additional derivations and computation notes; not needed to read the paper
- `proofs/` — scripts cited in the appendices (dimension-specific moment, row-sum and spatial computations), together with the companion notes they read (Markdown, in Chinese)
- `outputs/` — archived outputs of those scripts, and the Lean axiom audit log
- `lean/` — Lean 4 / Mathlib formalization (`lakefile.toml`, `lean-toolchain`); see `lean/README.md` and Section 7.1 of the manuscript for its scope

## Building

With a standard TeX Live installation (Latin Modern, AMS, mathtools, booktabs, microtype, hyperref, TikZ):

    cd triangle-paper
    latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

## Verification

All scripts use only the Python 3 standard library (Python ≥ 3.9) and exact integer/rational arithmetic. Run them from the repository root, without `-O`:

    python3 -B triangle-paper/replay.py
    python3 -B triangle-paper/first_edge.py
    python3 -B triangle-paper/star_check.py
    python3 -B proofs/nine-gluing-2026-12-16.py
    python3 -B proofs/ten-gluing-2026-12-16.py
    python3 -B proofs/nine-spatial-redteam-2026-12-17.py
    python3 -B proofs/ten-spatial-redteam-2026-12-17.py
    python3 -B proofs/ten-local-referee-2026-12-17.py
    python3 -B proofs/nine-moment-deepcheck-2026-12-17.py   # Appendix E
    python3 -B proofs/ten-moment-deepcheck-2026-12-17.py
    python3 -B proofs/row-sums.py
    python3 -B proofs/polygon-seed.py   # Appendix C (also rewrites proofs/polygon-seed.json)
    python3 -B proofs/start-ir.py       # Appendix C (also rewrites proofs/start-ir.json)

`replay.py` should report `"byte_identical": true`. The scripts check arithmetic and finite certificates only; the inequalities between infinite-lattice events are proved in the text.

Lean (requires `elan`; downloads Mathlib on first build):

    cd lean
    lake exe cache get
    python3 -B audit.py

The audit rebuilds the library and lists the axioms of each of the 1335 public theorems. Only `propext`, `Classical.choice` and `Quot.sound` occur, and the library contains no `sorry`. The formal statements keep the analytic window estimates (Step 1 of the proof of Theorem 7.1) as explicit hypotheses, so the formalization complements the written proof but does not replace it.

## License

MIT, see [`LICENSE`](LICENSE).
