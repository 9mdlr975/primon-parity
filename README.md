# PrimonParity

**How often can the even and odd heat capacities exchange order?** The rational primon gas has exactly one reversal. The same holds for every initial segment of at least two rational primes, and the finite reversal temperatures increase strictly to the infinite one. With gaps in the prime spectrum the number of reversals is unbounded. Even totally real quadratic fields exhibit arbitrarily many reversals.

This is a Lean 4.34.1 proof library. The public entry point is [PrimonParity.lean](PrimonParity.lean). The [theorem guide](PrimonParity/Headlines.lean) and [proof summary](PROOF_SUMMARY.md) identify the main statements. No hypothesis about zeta zeros enters the proofs.

## Main results

| System | Result | Lean declaration in `PrimonParity` |
|---|---|---|
| Rational primes | Unique reversal at $T^* = 0.5991656082484110410902386\ldots$. Both odd-sector excesses in energy and entropy peak there. | `rational_critical_point` |
| Rational primes near $T=1$ | Both sector capacities have leading term $(1-T)^{-2}$. Their even-minus-odd difference tends to $2\pi^2/3$. | `rational_boundary` |
| Initial segments | One prime gives equality throughout. Each longer prefix has exactly one crossing over all positive inverse temperatures. | `sharp_onset`, `truncation_reversal`, `Prefix.strict_convergence` |
| Distinct finite prime norms | At least one reversal whenever there are at least two modes. A unique lightest mode suffices. | `PrimeSystem.finite_reversal` |
| Arbitrary finite selections of ordinary primes | No upper bound on the count, even after fixing any finite initial pattern of inclusions and exclusions. | `Selection.unbounded_with_prefix` |
| Infinite selections | A dense set has accumulating sign changes at a genuine convergence boundary. | `recurrent_selections` |
| Gaussian field | Exactly one crossing at $T=0.6834633503166069030438646\ldots$. | `gaussian_field_reversal` |
| $\mathbb Q(\sqrt{838})$ | At least three changes, certified by alternating signs at $\beta=9/8,7/4,19/8,4$. | `real838_signs`, `real_field_multi_reversal` |
| $\mathbb Q(\sqrt{2p})$ | For every $n$ and $a>1$, an entire reduced residue class of prime parameters gives at least $n$ disjoint crossings in $1<\beta<a$. | `quadratic_progression` |
| All number fields | At the simple pole the surplus is $4\zeta_K(2)/\kappa_K^2$ with $\kappa_K$ the class-number residue. | `ideal_surplus` |

The progression depends on the requested count and window. Each field in it has discriminant $8p$. Thus the fields for different prime parameters are pairwise non-isomorphic. The three-crossing example and the unbounded family both use Mathlib's ideal-counting Dedekind zeta function.

## Universal mechanism

Use $k_B=1$ and $\beta=1/T$. Let $Z$ be the full bosonic product. The common parity mean is $m=Z(2\beta)/Z(\beta)^2$. Write $u=-\log m$, and take every difference in the order even minus odd. Then

$$
\log(Z_+/Z_-)=2\operatorname{artanh}(e^{-u})=\log\coth(u/2),\qquad
\Delta C=\frac{\beta^2}{\sinh u}\left(\coth(u)(u')^2-u''\right).
$$

For an Euler gas with $Z(c+\delta)\sim\kappa/\delta$ at $c>0$, the limit of $\Delta C$ is $4c^2 Z(2c)/\kappa^2$. More generally, assume $Z(c+r\delta)/Z(c+\delta)\to r^{-\alpha}$ for every $r>0$, with $\alpha>0$. As $\delta=\beta-c\downarrow0$,

$$
\delta^2 Z(\beta)^2\Delta C(\beta)\longrightarrow
4\alpha(2\alpha-1)c^2 Z(2c).
$$

Thus the eventual sign is positive above index $1/2$ and negative below it. At equality the scaled limit is zero and the formula alone gives no eventual sign. The proofs use positivity and monotone derivatives, so the input asymptotic is never differentiated without justification.

## Reproduce the proofs

The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and Mathlib. On a new checkout with the Lean toolchain manager installed, fetch the matching Mathlib cache once. Then run the three checks.

```sh
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker -v PrimonParity
```

On memory-constrained machines, setting `LEAN_NUM_THREADS=2` limits concurrent replay work. The proofs use Lean's default heartbeat budget. The [audit](VerifyAxioms.lean) rejects an extra dependency anywhere in a library theorem and requires the exact standard set for the listed public results.

Python is optional. The [numerical record](Spec/Numerics.md) describes the independent checks, dependencies, and cache regeneration. Every proposed numerical enclosure needed by the theorems is checked by Lean using integer arithmetic.

## Read the mathematics

- [Definitions and signs](Spec/Conventions.md) separates the two logarithms and states the domain of each result.
- [Proof guide](Spec/ProofGuide.md) explains the compact certificates, the cold bound, the cutoff theorem, and the field construction.
- [Numerical record](Spec/Numerics.md) distinguishes formal brackets from exploratory roots.
- [Release checks](RELEASE.md) records how to verify this source snapshot.

## Historical scope

The sector decomposition is preliminary. [I. Bakas and M. J. Bowick, *Curiosities of arithmetic gases* (1991)](https://doi.org/10.1063/1.529511) develop the boson and parafermion correspondence. [N. Chair, *The Euler-Riemann Gases, and Partition Identities* (2013)](https://arxiv.org/abs/1306.5415) describes the doubled-frequency boson and fermion decomposition and graded traces. The even and odd projection is the fixed-number-parity construction used by [B. Jankó, A. Smith and V. Ambegaokar (1994), equations (1.1) and (1.2)](https://arxiv.org/pdf/cond-mat/9402113). Applying these ingredients mode by mode gives the common factor $Z(2\beta)$ in the two parity sectors.

**Historical remark.** [D. Spector (1990)](https://doi.org/10.1007/BF02096755) gives the fermion-parity interpretation of the Möbius function. Holomorphy of the reciprocal zeta function on $\Re s>1/2$, with the removable singularity at 1 filled by zero, is a classical reformulation of the Riemann hypothesis. For the related Dirichlet-series and summatory Möbius criteria see [J. E. Littlewood (1912)](https://denisevellachemla.eu/transc-CRAS-1912-Littlewood-Redheffer.pdf) and [E. C. Titchmarsh, revised by D. R. Heath-Brown, *The Theory of the Riemann Zeta-Function*, second edition, §14.25](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf). These observations serve only as context.
