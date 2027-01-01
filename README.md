# Unconditional Goldbach Exceptional Set Below Square Root

Version 1.1.0 · January 1, 2027 · Peiwei Wu and Qian Peng

Qian Peng is the sole corresponding author. Contact [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

## Result and scope

Let $E(X)$ count positive even integers at most $X$ that cannot be written as the sum of two primes. Equal primes are allowed. The manuscript proves

$$
E(X) \ll X^{47/100} \qquad (X \ge 2)
$$

with an ineffective absolute constant. The previous release gave the exponent $79/159$. The proof combines a correlation estimate on a set of frequencies with a bound for groups of zeros at one modulus. The new comparisons in §7.4 and the weights in §8 allow the conductor cutoff $X^{53/100}$.

Section 13 also localizes the possible excess over $O(X^{0.45})$ on each sufficiently large block $[X,2X]$. Outside a bounded union of progressions $d \mid C!\,n$ with $X^{0.53}<d\le X^{0.55}$, at most $O(X^{0.45})$ exceptional integers remain. The stronger global exponent $0.45$ is open in this argument.

## Contents

| File | Purpose |
| --- | --- |
| `main.tex` | Complete manuscript, proofs, tables, disclosure and bibliography in one LaTeX source |
| `verify.py` | Standalone verifier with the full integer certificate embedded |
| `README.md` | Reproduction instructions and interpretation of the checks |
| `CITATION.cff` | Citation metadata and author identifiers |
| `LICENSE` | MIT licence for the software and accompanying documentation |

## Reproduce the finite checks

Use Python 3.9 or later with assertions enabled. From the directory containing this file run

```sh
python3 verify.py
```

From the parent directory the equivalent command is `python3 out_v110/verify.py`. The verifier uses only the Python standard library. It requires no network access, external data, optimizer or LaTeX installation. The options `-O` and `-OO` disable assertions and are rejected.

A successful run exits with status 0. Its final three lines are

```text
76 records, 2898 Gaussian rows, 18869 packet ranges, 3167840 interval tests including subdivisions
Largest cost 998950032 / 1000000000 < 999/1000
PASS for the finite inequalities. Analytic inputs and deductions require proof.
```

The program uses integer and rational arithmetic with outward rounding. Sections 5.5 and 8.3 explain the enclosures, subdivision tests and tails. The run also checks 2,700 complex Gaussian cells and their infinite tail, 28,260 coefficient comparisons and 3,860 prime-power lift examples.

Two printed ratios concern the same unmarked packet at $t=3.715$. The ratio must be at most one. For $A=400/159$ it lies between $0.983781$ and $0.983782$. For $A=80/33$ it lies between $1.941286$ and $1.941287$. Verifying the second interval confirms the obstruction in §13.1. It gives no lower bound on $E(X)$.

The computation checks the finite inequalities and exponent margins. The conductor-uniform character estimate, density estimates and Fourier argument require the written proofs. Section 3 credits Huixi Li’s preprint [Hexagon:2612.07415v1](https://hexagonmath.org/2612.07415v1) and gives a self-contained auxiliary proof of the form used here. The argument assumes no result from an unrefereed manuscript or external zero table.

## Citation and version history

Cite Peiwei Wu and Qian Peng, *Unconditional Goldbach Exceptional Set Below Square Root*, version 1.1.0, January 1, 2027. The [concept DOI](https://doi.org/10.5281/zenodo.25860118) identifies the series. The [v1.0.0 DOI](https://doi.org/10.5281/zenodo.25860119) identifies the earlier release, *The binary Goldbach exceptional set below the square-root barrier*. This package uses the concept DOI and assigns no new release DOI.

The manuscript uses the standard article class with AMS mathematics, booktabs, geometry and hyperref. All references are inline. No separate bibliography, figures or generated files are required.
