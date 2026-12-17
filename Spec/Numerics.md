# Numerical record

## Formal brackets

Every endpoint is an exact rational. Both inequalities in each row are strict. The inverse-temperature widths are $10^{-43}$ and the temperature widths are $10^{-42}$. See [UniquenessQ](../PrimonParity/UniquenessQ.lean) and [FieldReversals](../PrimonParity/FieldReversals.lean).

| Spectrum | Quantity | Lower endpoint | Upper endpoint |
|---|---|---|---|
| Rational | $\beta^*$ | 1.6689876492133457708276253116187275583706702 | 1.6689876492133457708276253116187275583706703 |
| Rational | $T^*$ | 0.599165608248411041090238632391632379599054 | 0.599165608248411041090238632391632379599055 |
| Gaussian | $\beta^*$ | 1.4631362450331257187804335426931752811116307 | 1.4631362450331257187804335426931752811116308 |
| Gaussian | $T^*$ | 0.683463350316606903043864616465966470767994 | 0.683463350316606903043864616465966470767995 |

## How the certificates work

[Differences](../PrimonParity/Differences.lean) controls the Euler transformation for step 1 (eta) and step 2 (the character modulo 4). The first 192 rows have integer Pascal weights. Uniformly for $s\ge1$ and derivative orders $j=0,1,2,3$, the omitted rows contribute at most

$$
4(1+5\cdot192)^3/2^{193}.
$$

At a centre $a$ with $|s-a|\le1/2$, the first $n$ Taylor terms of the finite approximation have error at most $192\cdot6^{j+n}/(2^n n!)$. The cover uses $n=25$ and the four fine endpoints use $n=60$. Integer enclosures use denominator $10^{60}$. For logs the argument is first divided by a power of two. The odd series then has argument at most $1/3$ and the omitted tail is explicitly bounded.

The [prefix grid](../PrimonParity/PrefixChecks.lean) uses a different input check. For $\beta=t/256$, a witness $w$ for $10^{18}p^{-\beta}$ must satisfy $w^{256}p^t\le10^{4608}\le(w+1)^{256}p^t$. [PrimeCache](../PrimonParity/PrimeCache.lean) verifies primality and order, including every gap. The [real quadratic calculation](../PrimonParity/CharacterSigns.lean) instead uses three successive integer square roots, a periodic character check, and a Dirichlet remainder. All these bounds are proved in Lean.

## Independent calculations

The decimal roots below are exploratory. A sign scan can miss an even number of roots within one sampling interval. For discriminant 3352 Lean proves at least three changes, without asserting that these are all the zeros. For the other tabulated discriminants besides −4 and 3352, the individual root locations have numerical support only.

| Fundamental discriminant | Sampled inverse temperatures at sign changes |
|---|---|
| $-4$ | 1.4631362450331257187804335426931752811116 |
| $-3$ | 1.4652434802804559242126775902971857878000 |
| $5$ | 1.3329779953021948082536835916218235956909 |
| $-23$ | 3.5913540749705340564250943324453275542587 |
| $8$ | 1.3295950884560732499114060409024576984891 |
| $-7$ | 1.6609539369777572853630877474349385854168 |
| $12$ | 1.3878479111965139895837566697160698286523 |
| $13$ | 1.4546536921015342195171448113257792087146 |
| $-8$ | 1.8882627524731296468693660103213460863028 |
| $-11$ | 2.1901722632023059269004788906171098778697 |
| $17$ | 1.4549733969118500389348703857327704087975, 3.3865816875038821303030718879555401371551 |
| $3352$ | 1.3819424148343394258513976371813657451324, 2.2313947540990974595802066039542427505952, 2.4431004663150624040458193299382079133548 |
| $6905$ | 1.3462303366310645592455544305105822595996, 1.9781146846830363334253247704419880679305, 2.8949585393570266913148702916021483981403 |
| $-2335$ | 1.3435546144017221431232896026379741852671, 1.9394076972929913870675197448489740978237, 2.8499909440008623808966879448804039576056 |

For the finite example with norms $2,4$ and ten copies of $256$, the observed inverse temperatures are approximately 1.07157051, 1.27560028 and 1.68246713. Lean certifies opposite signs at successive values $12/25,9/20,1/3,1/4$ of $2^{-\beta}$.

## Reproduction

Python 3.10 or later with the packages in [requirements.txt](../requirements.txt) can run these checks from the repository root. Install the dependencies in a separate virtual environment. The Lean proofs build without Python.

```sh
python -m pip install -r requirements.txt
python experiments/explore.py
python experiments/fields.py
python experiments/check_brackets.py
python scripts/reproduce.py
lake env lean tests/Certificates.lean
```

- `explore.py` uses 64 decimal digits. It compares direct differentiation of the log contrast to the hyperbolic formula with an absolute tolerance of $10^{-50}$. It also checks a prime-product approximation at $s=32$, the first 17 truncations, the generalized example and eleven quadratic discriminants.
- `fields.py` screens truncated products in the family $D=8p$. It validates the character against the Kronecker symbol, then uses 65-digit Arb series for $\zeta L$. At the three discriminants 3352, 6905 and −2335 it checks opposite signs $10^{-45}$ on either side of each Newton estimate.
- `check_brackets.py` reads the Lean constants, checks reciprocal inclusion using rational arithmetic, and evaluates the four endpoint curvatures with 90-digit Arb series.
- `reproduce.py` rebuilds the six generated files in a temporary directory and checks byte equality. The data generators supply integer witnesses. The kernel separately verifies their relation to real quantities.
- `tests/Certificates.lean` checks rejection of wrong signs, invalid Taylor inputs, changed cache endpoints, a composite, a skipped prime and a false root bound.
