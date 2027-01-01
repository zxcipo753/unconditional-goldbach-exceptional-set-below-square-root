# The binary Goldbach exceptional set below the square-root barrier

**Peiwei Wu and Qian Peng** · v1.0.0 · January 1, 2027  
Sole corresponding author — [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Repository](https://github.com/zxcipo753/unconditional-goldbach-exceptional-set-below-square-root) · [Manuscript](main.tex) · [Verifier](verify.py) · [Citation](CITATION.cff) · [MIT license](LICENSE)

Let $E(X)$ count positive even integers up to $X$ that cannot be expressed as a sum of two primes. Equal primes are allowed. The preprint proves the unconditional bound

$$
E(X) \ll X^{79/159} = X^{1/2-1/318}.
$$

The implied constant is ineffective because the argument uses Siegel's theorem. The proof uses no GRH and no theorem from an unrefereed 2025–2026 manuscript. The comparison with recent preprints concerns the analytic inputs. Section 3 credits [Huixi Li, Theorem 1.1 (December 2026)](https://hexagonmath.org/2612.07415v1) for the arbitrary-modulus Burgess bound and gives a self-contained proof of the auxiliary form used here.

## Reproduce the finite certificate

From the release directory, use Python 3.9 or later with assertions enabled.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

The verifier needs only the standard library. It reads no external data, uses no network or optimizer, and embeds the certificate in `CERT`. A successful run exits with status 0 and reports

```text
3860 finite prime-power lift checks passed.
Scales, first-zero comparisons and small real parameters passed.
35 records, 1386 Gaussian rows, 7522 packet ranges, 698038 interval tests including subdivisions
Largest certified cost = 998000031/1000000000 = 0.998000031 < 0.999
PASS for the finite inequalities.
```

The interval tests use directed integer rounding and rational arithmetic. They check the inequalities in Sections 7–8 using published first-zero bounds as data. The prime-power examples illustrate Section 3.4. The general analytic arguments and the published inputs require mathematical review.

## Reading guide

| Sections | Argument |
| --- | --- |
| 1–3 | The theorem, classical inputs and the auxiliary character-sum lemma |
| 4–6 | Prime response, Graham's sieve, centered Gaussian tests and exponential weights |
| 7–8 | First-zero comparisons, packet bounds and the finite certificate |
| 9–11 | Restricted density estimates, bilinear approximation and correlation |
| 12–13 | A possible Siegel zero, positivity and the dyadic conclusion |
| 14 | Sharp absolute-counting criterion, cube conductors and the $33/53$ alternative |

The single source file `main.tex` uses the standard article class with `amsmath`, `amssymb`, `amsthm` and `hyperref`. It includes its bibliography and needs no external figures or bibliography database. On a typesetting host, compile twice to resolve references.

## Citation

Peiwei Wu and Qian Peng (2027). *The binary Goldbach exceptional set below the square-root barrier*. Version 1.0.0. Manuscript and verification software. [GitHub](https://github.com/zxcipo753/unconditional-goldbach-exceptional-set-below-square-root).

Machine-readable citation and archive metadata are in [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json).
