# PrimonParity proof summary

**The rational gas reverses exactly once. The number of reversals is unbounded even for totally real quadratic fields.** All results apply to both statistics. The convention is $k_B=1$, $T=1/\beta$, and $\Delta C=C_+-C_-$.

## Certified open intervals

| Spectrum | Quantity | Lower endpoint | Upper endpoint |
|---|---|---|---|
| Rational | $T^*$ | 0.599165608248411041090238632391632379599054 | 0.599165608248411041090238632391632379599055 |
| Rational | $\beta^*$ | 1.6689876492133457708276253116187275583706702 | 1.6689876492133457708276253116187275583706703 |
| Gaussian | $T^*$ | 0.683463350316606903043864616465966470767994 | 0.683463350316606903043864616465966470767995 |
| Gaussian | $\beta^*$ | 1.4631362450331257187804335426931752811116307 | 1.4631362450331257187804335426931752811116308 |

For both spectra, the odd sector has the larger heat capacity for $0<T<T^*$. The even sector has the larger heat capacity for $T^*<T<1$. For the rational gas, $U_- - U_+$ and $S_- - S_+$ both attain their unique global maxima at $T^*$. The uniqueness proof checks a regular numerator on 192 closed intervals per spectrum and controls $\beta\ge4$ analytically.

## Theorem index

Names are relative to `PrimonParity`. Source paths are relative to [PrimonParity/](PrimonParity/).

| Declaration | Source | Result |
|---|---|---|
| `arithmetic_sectors` | [Arithmetic.lean:139](PrimonParity/Arithmetic.lean#L139) | Liouville and squarefree Möbius state sums |
| `PrimeSystem.factorization`, `PrimeSystem.invariance` | [GeneralEuler.lean:237](PrimonParity/GeneralEuler.lean#L237), [GeneralEuler.lean:242](PrimonParity/GeneralEuler.lean#L242) | Common factor $Z(2\beta)$ and equality of $\Delta F, \Delta U, \Delta S, \Delta C$ |
| `PrimeSystem.artanh_sum`, `universal_criterion` | [GeneralEuler.lean:145](PrimonParity/GeneralEuler.lean#L145), [Criterion.lean:51](PrimonParity/Criterion.lean#L51) | $u=-\log m=2\sum_i\operatorname{artanh}(N_i^{-\beta})$. The sector log ratio is $2\operatorname{artanh}(m)$. The curvature sign is that of $\coth(u)(u')^2-u''$. |
| `rational_critical_point`, `first_law` | [Headlines.lean:45](PrimonParity/Headlines.lean#L45), [Thermodynamics.lean:118](PrimonParity/Thermodynamics.lean#L118) | Global uniqueness, both brackets and simultaneous strict maxima |
| `rational_boundary` | [Headlines.lean:73](PrimonParity/Headlines.lean#L73) | $(1-T)^2 C_\pm\to1$, yet $\Delta C\to4\zeta(2)=2\pi^2/3$ |
| `PrimeSystem.hagedorn_surplus`, `ideal_surplus` | [HagedornSurplus.lean:164](PrimonParity/HagedornSurplus.lean#L164), [Headlines.lean:86](PrimonParity/Headlines.lean#L86) | $4c^2 Z(2c)/\kappa^2$ for a simple pole, hence $4\zeta_K(2)/\kappa_K^2$ for every number field |
| `PrimeSystem.regular_surplus` | [Scaling.lean:126](PrimonParity/Scaling.lean#L126) | At growth index $\alpha>0$, $(\beta-c)^2Z^2\Delta C\to4\alpha(2\alpha-1)c^2 Z(2c)$ |
| `truncation_reversal`, `sharp_onset`, `Prefix.strict_convergence` | [Truncations.lean:59](PrimonParity/Truncations.lean#L59), [Truncations.lean:96](PrimonParity/Truncations.lean#L96), [MonotoneThresholds.lean:45](PrimonParity/MonotoneThresholds.lean#L45) | Equality for one prime. Exactly one reversal for each initial segment of length $k\ge2$ on $T>0$, with $1/4<T_k<1$ and $T_k$ strictly increasing to $T^*$. |
| `PrimeSystem.finite_reversal`, `multi_reversal` | [FiniteExistence.lean:198](PrimonParity/FiniteExistence.lean#L198), [MultiReversal.lean:103](PrimonParity/MultiReversal.lean#L103) | Existence for finite spectra with at least two modes and unique minimum. At least three reversals for norms $2,4$ and ten copies of $256$. |
| `unbounded_finite_reversals`, `recurrent_selections` | [Unbounded.lean:103](PrimonParity/Unbounded.lean#L103), [Headlines.lean:107](PrimonParity/Headlines.lean#L107) | Arbitrarily many for finite ordinary prime selections. Infinitely many accumulating at 1 for a dense set of infinite selections. |
| `gaussian_field_reversal`, `real838_signs`, `real_field_multi_reversal` | [FieldReversals.lean:93](PrimonParity/FieldReversals.lean#L93), [FieldReversals.lean:102](PrimonParity/FieldReversals.lean#L102), [FieldReversals.lean:114](PrimonParity/FieldReversals.lean#L114) | Unique for $\mathbb Q(i)$. Signs $+,-,+,-$ at $9/8,7/4,19/8,4$ give at least three for $\mathbb Q(\sqrt{838})$. |
| `quadratic_progression` | [Headlines.lean:96](PrimonParity/Headlines.lean#L96) | For every $n$ and $a>1$, a reduced progression of primes $p\equiv3\pmod4$ gives fields $\mathbb Q(\sqrt{2p})$ of discriminant $8p$ with at least $n$ disjoint sign-changing intervals in $1<\beta<a$. |

## Verification

Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The 89 library modules contain 15,961 lines. The audit and regression file bring the total to 16,122 Lean lines.

- `lake build` exited 0 with zero errors and warnings.
- `lake env lean VerifyAxioms.lean` exited 0. All 72 public results use exactly `[propext, Classical.choice, Quot.sound]`. All 2,725 library theorem declarations passed the dependency audit.
- `lake env leanchecker -v PrimonParity` exited 0 and replayed all 89 modules.
- Nine rejection checks passed, six generated files reproduced byte for byte, and the prohibited-source scan found zero matches.

[Release certificate](RELEASE.md) · [Proof guide](Spec/ProofGuide.md) · [Numerical scope](Spec/Numerics.md)
