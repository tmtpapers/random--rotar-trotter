# Formal Verification and Numerical Reproduction Archive: *Non-asymptotic bounds for the random Rotar central limit theorem via Trotter operators*

 [![Paperlane Lean:
    builds](https://pragyaangaur.dev/paperlane/lean/tmtpapers/random--rotar-trotter.svg)](https://pragyaangaur.de
    v/paperlane/lean/tmtpapers/random--rotar-trotter.html)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24963497.svg)](https://doi.org/10.5281/zenodo.24963497)

This repository contains the zero-`sorry` Lean 4 formalization (`Papers.Y2026RandomRotarTrotter`) and the R reproduction script (`r_scripts/plot_nonfeller_rotar.R`) accompanying the paper:

> **Non-asymptotic bounds for the random Rotar central limit theorem via Trotter operators**  
> **Author:** Tran Manh Tuong (*Faculty of Data Science, University of Finance -- Marketing, Ho Chi Minh City, Vietnam*; `tmtuong@ufm.edu.vn`)

## 1. Environment and Versions

- **Lean 4 toolchain:** `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`)
- **Mathlib (`mathlib4`):** commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`, pinned in `lake-manifest.json`)
- **R:** `R >= 4.1` with `ggplot2` (for reproducing Figure 1)

## 2. Reproducing the Lean 4 Formal Verification

With [`elan`](https://github.com/leanprover/elan) installed, run:

```bash
lake exe cache get
lake build
lake env lean Papers/Y2026RandomRotarTrotter/AxiomAudit.lean
```

The final command prints `#print axioms` for all 8 public theorems in `Papers/Y2026RandomRotarTrotter/Statements.lean`, confirming zero `sorryAx` and dependence exclusively on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Lean 4 Theorem (`Statements.lean`) | Paper Result |
| :--- | :--- |
| `rotar_global_bound`, `rotar_chars_unit_bounds` | Lemma 3.1 (`lem:rotar_global_bound`) |
| `rotar_char_equiv` | Lemma 3.2 (`lem:equiv_char`) |
| `trotter_ibp_bound` | Lemma 3.3 (`lem:ibp_trotter`) |
| `random_rotar_trotter_rate` | Theorem 3.4 (`thm:trotter_rate`) |
| `trotter_kolmogorov_smoothing` | Lemma 3.5 (`lem:smoothing`) |
| `random_rotar_kolmogorov_rate` | Theorem 3.6 (`thm:kolmogorov_wasserstein_rates`, Kolmogorov bounds in $\kappa_{\nu_n}^{\mathrm{rand}}$ and $\Lambda_{\nu_n}$, $W_1$ bound in $\Lambda_{\nu_n}$) |
| `random_rotar_wasserstein_kappa_rate` | Theorem 3.6(a) (unconditional $W_1$ bound in $\kappa_{\nu_n}^{\mathrm{rand}}$) |

## 3. Reproducing Figure 1

Run from the repository root:

```bash
mkdir -p manuscript/figures
Rscript r_scripts/plot_nonfeller_rotar.R
```

This evaluates $F_m(x) - \Phi(x)$ via Fourier-inversion quadrature of the $2^m$-component Gaussian mixture (cross-checked against direct enumeration for $m \le 8$ with maximum absolute error $< 10^{-13}$) and writes `manuscript/figures/nonfeller_rotar_convergence.pdf`.

## 4. License

Released under the [MIT License](LICENSE).
