# Unconditional Goldbach Exceptional Set Below Square Root

Peiwei Wu and Qian Peng · v1.2.0 · January 1, 2027

Qian Peng is the sole corresponding author. Email [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

Let $E(X)$ count the positive even integers up to $X$ that cannot be written as a sum of two primes. The primes may coincide. The preprint gives an unconditional proof of

$$
E(X) \ll X^{9/20} = X^{0.45} \qquad (X\ge 2).
$$

The implied constant is absolute and ineffective. Section 2.6 explains the source of ineffectivity. Sections 12 and 13 explain how the real-zero estimate enters the conclusion.

## Reproduce the finite calculation

From the directory containing `verify.py`, run

```sh
python3 -I -B verify.py
```

Use Python 3.9 or later with assertions enabled. The program uses four worker processes and only the Python standard library. All coefficients are embedded. It runs offline without an optimizer, external zero data or input files. A successful run exits with status 0 and prints the following totals.

| Check | Count |
|---|---:|
| Certificate records | 101 |
| Gaussian rows | 4,211 |
| Packet ranges | 35,437 |
| Interval tests, including subdivisions | 3,740,720 |
| Rectangle tests | 20,349,160 |
| **Interval and rectangle tests combined** | **24,089,880** |

The largest record cost is $998800031/1000000000=0.998800031$, below $9999/10000$. It occurs in the type R interval $[0.430,0.440]$. Sections 8.2–8.4 explain the record format and how integer enclosures cover continuous ranges.

The combined count excludes the 16,960 auxiliary quotient cells, 28,260 coefficient comparisons, 3,860 prime-power lift examples and the separate 4,096-rectangle comparison at $t=3.715$. The program checks finite inequalities and exponent margins. It does not enumerate Goldbach exceptions or establish the uniform analytic estimates by computation.

## What changed

| Version | Exceptional-set exponent | Common modulus up to | Weight parameter $A$ in (4.1) |
|---|---:|---:|---:|
| v1.0.0 | $79/159$ | $X^{80/159}$ | $53/20$ |
| v1.1.0 | $47/100$ | $X^{53/100}$ | $400/159$ |
| v1.2.0 | $9/20$ | $X^{11/20}$ | $80/33$ |

Version 1.0.0 already used the spectral approximation and marked a minimum in each packet. Version 1.1.0 introduced conditioning on the first occurrences and forward and reverse comparisons for conjugate pairs. Its Fourier argument already applied at squared probability mass $X^{-0.45}$. The progressions discarded in the last step still cost $O(X^{0.47})$.

Version 1.2.0 strengthens the estimate at one modulus. Sections 5.6–5.7 bound earlier zeros on quotient characters and compensate for a higher shift on the tested characters using a local pair term. Sections 6–8 use a sieve weight with two slopes, degree-four comparisons and marked minima up to 4.2. Section 8.5 compares the coefficients at $t=3.715$. The new choice satisfies $(3/4)As=1$ at $s=11/20$, so the progression count and the Fourier argument now both give exponent $9/20$.

The short-sum argument in Sections 2.2 and 3 is self-contained via the Stepanov–Weil method. Section 3 credits Huixi Li’s quantitative result for arbitrary moduli, [Hexagon:2612.07415v1](https://hexagonmath.org/2612.07415v1), and proves the qualitative estimate used here.

## Files

| File | Contents |
|---|---|
| `main.tex` | Complete manuscript with inline bibliography |
| `verify.py` | Standalone verifier and embedded certificate |
| `README.md` | Release history and reproduction instructions |
| `CITATION.cff` | Citation metadata for the software |
| `LICENSE` | MIT license |

## Citation

Peiwei Wu and Qian Peng, *Unconditional Goldbach Exceptional Set Below Square Root*, v1.2.0, January 1, 2027. [Zenodo concept DOI 10.5281/zenodo.25860118](https://doi.org/10.5281/zenodo.25860118) identifies the series across versions.

First published January 1, 2027 as *The binary Goldbach exceptional set below the square-root barrier*, [v1.0.0, DOI 10.5281/zenodo.25860119](https://doi.org/10.5281/zenodo.25860119). Version 1.1.0 uses the current title. Cite the version number alongside the concept DOI to identify this revision.
