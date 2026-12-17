# Proof guide

The central distinction is between an initial segment of primes and a spectrum with gaps. Adding the next rational prime moves the unique crossing in a fixed direction. A sufficiently distant block can instead create new crossings. Quadratic fields can reproduce any finite collection of the latter sign tests.

## 1. The positive measures

For energies $E_i=\log N_i$, expand the two logarithms into absolutely convergent Laplace series. The log partition has an atom of weight $1/j$ at $jE_i$ for each $j\ge1$. The potential $u=-\log m$ keeps only odd $j$ with weight $2/j$. [GeneralEuler](../PrimonParity/GeneralEuler.lean) proves both expansions. [Laplace](../PrimonParity/Laplace.lean) differentiates using a slightly smaller inverse temperature to dominate each additional energy factor.

For the odd-power series denote the moments of orders zero through three by $u,V,W,R$, so $u'=-V$, $V'=-W$, and $W'=-R$. The sign of $C_+-C_-$ is the sign of

$$
I=(1+m^2)V^2-(1-m^2)W.
$$

All statistical dependence has disappeared. [Thermodynamics](../PrimonParity/Thermodynamics.lean) also proves the first laws directly from the projected partitions.

## 2. Why the rational and Gaussian crossings are unique

The second derivative of the log ratio need not be monotone. [Numerator](../PrimonParity/Numerator.lean) writes $m=A/B$ and uses a different function. Let

$$
D=A'B-AB',\qquad H=B^2-A^2,\qquad F=D'H-DH'.
$$

Then $L'=2D/H$, $L''=2F/H^2$, and $F'=D''H-DH''$. With $d(s)=1-2^{1-s}$, write $Z(s)=R(s)/d(s)$. The regular factor is $R=\eta$ over the rationals and $R=\eta L(\cdot,\chi_4)$ over the Gaussian field. Use

$$
A=d(\beta)^2R(2\beta),\qquad B=R(\beta)^2d(2\beta).
$$

The [rational](../PrimonParity/GridQ.lean) and [Gaussian](../PrimonParity/GridGaussian.lean) certificates each cover 192 closed cells of width $1/64$.

| Inverse temperature | Certified inequality | Consequence |
|---|---|---|
| $1<\beta\le5/4$ | $F>0$ | Even sector has larger heat capacity |
| $5/4\le\beta\le15/8$ | $F'<0$ | At most one zero. Opposite signs at the fine endpoints give existence. |
| $15/8\le\beta\le4$ | $F<0$ | Odd sector has larger heat capacity |

For the remaining half-line, [Variance](../PrimonParity/Variance.lean) uses the identity

$$
uW-V^2=\tfrac12\sum_{i,j} a_i a_j (E_i-E_j)^2,
$$

where the indices now run over odd prime powers, and $a_i$ includes the Boltzmann weight. A single unordered pair gives a lower bound. At $\beta=4$ the proof compares it with $(uV)^2$ using the norm pairs $(2,3)$ and $(2,5)$. A shift by $h\ge0$ reduces $(uV)^2$ by at least the factor $2^{-4h}$ in the sense of an upper bound, while either witness pair retains at least that fraction. Since $u\coth u\le1+u^2/2$, the sign stays negative. [Maxima](../PrimonParity/Maxima.lean) then integrates the sign information via strict derivative tests on both temperature intervals.

## 3. The pole and its generalization

A leading equivalent cannot in general be differentiated term by term. Here $Z'$ is increasing and $Z''$ decreasing. For $\delta=\beta-c$, slopes between $c+\delta$ and $c+r\delta$ bound the derivative from either side as $r\to1$. Applying this twice in [Pole](../PrimonParity/Pole.lean) gives

$$
\delta Z\to\kappa,\qquad \delta^2 Z'\to-\kappa,\qquad \delta^3 Z''\to 2\kappa.
$$

For $Y=1/Z$ this implies $Y\to0$, $Y'\to1/\kappa$, and $Y Y''\to0$. Hence $m=Z(2\beta)Y^2$ has limits $0,0,2Z(2c)/\kappa^2$ for its first three jet entries. Substitution into the log contrast yields the surplus. The individual logarithms retain the common divergent term.

[RegularVariation](../PrimonParity/RegularVariation.lean) applies the same secant idea to $Z(c+r\delta)/Z(c+\delta)$. The normalized derivatives converge to $-\alpha$ and $\alpha(\alpha+1)$ at $r=1$. [Scaling](../PrimonParity/Scaling.lean) obtains the coefficient $4\alpha(2\alpha-1)c^2 Z(2c)$ for $\delta^2 Z^2\Delta C$. The simple-pole case recovers the residue law.

## 4. All finite initial segments

For a single prime $p_i$ put $v_i=E_i/\sinh(\beta E_i)$ and $a_i=E_i\coth(\beta E_i)$. Then $V=\sum v_i$, $W=\sum v_i a_i$, and $R=\sum v_i(a_i^2+v_i^2)$. At any zero of $I$,

$$
V I'=(1-m^2)(VR-W^2-V^4).
$$

A sufficient condition for a downward crossing is $X(z)=R-2zW+z^2 V<V^3$ for some centre $z$. The unnormalized centred moment $X$ is nonnegative, increases with the number of primes, and decreases with inverse temperature. This proves the [rectangle tests](../PrimonParity/Centered.lean) that combine many prime counts at once.

- For $0<\beta\le1$, normalized mode inequalities reduce positivity to the estimate at 1.
- Up to $5/4$, the elementary bound $\log p_{k+1}\le1+\sum_{i=1}^k\log p_i/(p_i-1)$ follows from the prime valuations of a factorial. [PrefixDichotomy](../PrimonParity/PrefixDichotomy.lean) gives either a narrow energy range or $(\beta-1)V>1.26$ for $k\ge15$. In the latter case [PoleVariance](../PrimonParity/PoleVariance.lean) bounds $(\beta-1)^3 X(1/(\beta-1))$ by $2<1.26^3$.
- Up to $15/8$, finite checks through 192 modes overlap with a bound for all larger cutoffs using the complete rational gas. From $15/8$ through 4 the grid treats up to 32 modes. Every further mode has enough energy to preserve the negative sign. For $\beta\ge4$ the pair $(2,3)$ works uniformly.
- [Transverse](../PrimonParity/Transverse.lean) converts downward passage at every zero into global uniqueness. [ThresholdComparison](../PrimonParity/ThresholdComparison.lean) proves that the next prime forces strict negativity at the old root for sufficiently long prefixes. The [remaining comparisons](../PrimonParity/ThresholdGrid.lean) use the same rational grid. Moment convergence at fixed $\beta>1$ gives convergence of the roots.

For an arbitrary finite spectrum with a unique minimum and at least two modes, [FiniteExistence](../PrimonParity/FiniteExistence.lean) instead studies $L(\beta)-\beta E_{\min}$. It is negative in the interior and tends to zero at both ends. The mean value theorem forces positive curvature followed by negative curvature.

## 5. Ordinary prime subsets and real fields

[PrimeBlock](../PrimonParity/PrimeBlock.lean) keeps a finite low-energy spectrum and adds a long block after a gap. At a chosen upper endpoint $a>1$ the block's speed can be made smaller than one. At 1 it can be made arbitrarily large. At an intermediate point where it equals one, its second moment is at least the lowest energy of the block. This forces negative curvature. Nearer 1 the large speed restores the positive sign.

The strict signs are open conditions in the product topology on prime selections. Baire's theorem supplies selections with changes in every right neighbourhood of 1. [BoundarySelections](../PrimonParity/BoundarySelections.lean) also forces divergent reciprocal sums on both sides of the selection. The selected product diverges at 1 and its residue normalization tends to zero. Any finite list of strict tests survives a sufficiently long truncation.

In a quadratic field, inert primes supply a bounded background near one because their norms are squared. Split primes contribute twice. [FieldWindows](../PrimonParity/FieldWindows.lean) constructs a limiting split and inert pattern with as many windows as desired. Only finitely many splitting decisions are needed to preserve finitely many strict tests. [SplittingPatterns](../PrimonParity/SplittingPatterns.lean) prescribes them by the Chinese remainder theorem and Dirichlet's theorem. [Progressions](../PrimonParity/Progressions.lean) passes the result to an entire reduced class of primes.

[QuadraticOrder](../PrimonParity/QuadraticOrder.lean) proves the integral basis and [Splitting](../PrimonParity/Splitting.lean) applies Kummer–Dedekind at every prime, including 2. [DedekindProduct](../PrimonParity/DedekindProduct.lean) groups the actual ideal sum into these local factors. No assumption of unique factorization of elements is needed.

For the concrete discriminant 3352, the character is $\chi_{-8}(n)(n/419)$. [CharacterSums](../PrimonParity/CharacterSums.lean) proves a uniform partial-sum bound of 28 and cancellation after 1,676 terms. Summation by parts controls the remaining logarithmic moments at the four sample points and their doubles. [FieldReversals](../PrimonParity/FieldReversals.lean) transfers the signs to the ideal partition.
