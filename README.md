# An unconditional Goldbach exceptional set bound of exponent 0.42

Peiwei Wu and Qian Peng · 1 January 2027 · v1.3.1

[Concept DOI](https://doi.org/10.5281/zenodo.25860118) · [v1 DOI: 10.5281/zenodo.25860119](https://doi.org/10.5281/zenodo.25860119) · [GitHub repository](https://github.com/zxcipo753/unconditional-goldbach-exceptional-set-below-square-root)

## Result

Let $E(X)$ count positive even integers at most $X$ that cannot be written as a sum of two primes, allowing the primes to coincide. The manuscript proves

$$E(X)\ll X^{0.42}.$$

The implied constant is ineffective because the treatment of a possible exceptional real character uses Siegel's estimate. The proof combines cancellation for characters of arbitrary conductor, a zero-density estimate with coefficient $2.48$, and a six-segment divisor detector that averages sliding windows before applying Cauchy's inequality.

At exponent $0.40$, a rational dual certificate forces cost greater than $1.19$ in the specified covering problem for a real minimum in $[0.578,0.584]$. The certificate uses 44 tests, the record's 47 Gaussian columns and a further 27,698 Gaussian columns, together with the allowance and divisor detector. The bound applies to the stated weights and loss rules. It leaves the exceptional-set estimate at exponent $0.40$ open.

## Contents

| File | Contents |
| --- | --- |
| `main.tex` | Manuscript, analytic proofs, interval estimates and exact coefficient tables |
| `verify.py` | Standalone verifier with the same integer tables |
| `CITATION.cff` | Software citation and corresponding author |
| `.zenodo.json` | Preprint metadata |
| `README.md` | Mathematical summary and reproduction instructions |
| `LICENSE` | MIT terms for the verifier |

## Reproducing the finite checks

Run the following command in the directory containing the script with Python 3.9 or later.

```sh
python3 -I -B verify.py
python3 -I -B verify.py --check-release main.tex
```

The verifier uses the Python standard library, six worker processes, integer arithmetic and rational enclosures. It reads no external data and requires no network connection. Keep assertions enabled.

The positive certificate comprises 64 auxiliary rows and 117 records containing 4,320 Gaussian rows. A successful run checks 99,869 packet ranges, 14,732,080 interval tests including subdivisions and 58,502,463 rectangle tests. The largest record cost is $999800028/1000000000<1$. The script also checks the detector comparison, the smaller real parameters and the dual inequalities at $A=20/9$.

An exit status of zero confirms these finite tests. The 28,260 coefficient comparisons and 3,860 lift examples illustrate the local calculations in Section 3. The uniform cancellation theorem, the limiting arguments, the density estimates and the Fourier reduction are proved analytically in the manuscript.

## Citation and licensing

Use the concept DOI above and specify the version when citing the finite certificate. The manuscript is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification script is distributed under the [MIT License](LICENSE).

Correspondence may be addressed to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).
