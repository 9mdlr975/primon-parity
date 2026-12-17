# Conventions and theorem domains

The public namespace is `PrimonParity`. Boltzmann's constant is one. A partition function is a function of inverse temperature $\beta$. In proofs the names `b` and `x` often denote $\beta$. For any observable $f$, `atTemp f T` evaluates $f(1/T)$.

## Projections

A prime system assigns each index $i$ a real norm $N_i>1$. Different indices may have the same norm. Write $q_i=N_i^{-\beta}$. The input is summability of the $q_i$ for $\beta>c\ge0$, or equivalently convergence to a positive finite product via [`PrimeSystem.ofProduct`](../PrimonParity/GeneralEuler.lean).

$$
Z_B=Z=\prod_i(1-q_i)^{-1},\qquad
Z_F=\prod_i(1+q_i)=\frac{Z(\beta)}{Z(2\beta)}.
$$

The order parameter is the expectation of the parity sign. For a nonempty spectrum it lies strictly between zero and one.

$$
m=\prod_i\frac{1-q_i}{1+q_i}=\frac{Z(2\beta)}{Z(\beta)^2},
\qquad Z_\pm^{(a)}=\frac{Z_a}{2}(1\pm m).
$$

For the rational primes $Z=\zeta$. The bosonic signed trace is $\zeta(2\beta)/\zeta(\beta)$ and the fermionic signed trace is $1/\zeta(\beta)$. In [`arithmetic_sectors`](../PrimonParity/Arithmetic.lean), the state indexed by $n\ge1$ has energy $\log n$. Its sign is $\lambda(n)=(-1)^{\Omega(n)}$, where $\Omega$ counts prime factors with multiplicity. The fermionic state space keeps exactly the squarefree integers. There the sign is $\mu(n)$.

## Two logarithms

The functions have different arguments in the inverse hyperbolic tangent.

| Lean | Formula |
|---|---|
| `orderParam Z` | $m$ |
| `potential Z` | $u=-\log m=\log(Z(\beta)^2/Z(2\beta))=2\sum_i\operatorname{artanh}(q_i)$ |
| `logRatio (sectors Z a)` | $L=\log(Z_+/Z_-)=2\operatorname{artanh}(m)=\log\coth(u/2)$ |

Thus $m=e^{-u}$. Direct differentiation gives $L'=-u'/\sinh u$ and

$$
L''=\frac{\coth u\,(u')^2-u''}{\sinh u}.
$$

The rational formula $L''=2[m''(1-m^2)+2m(m')^2]/(1-m^2)^2$ is convenient at the pole. All primes and double primes on functions here denote derivatives in $\beta$.

## Observables

For a positive partition $Y$, set $\ell=\log Y$.

| Lean | Observable |
|---|---|
| `freeEnergy Y` | $F=-\ell/\beta$ |
| `energy Y` | $U=-\ell'$ |
| `entropy Y` | $S=\ell+\beta U$ |
| `capacity Y` | $C=\beta^2\ell''$ |

The four functions with a `delta` prefix subtract the odd value from the even value. Each sector gets the same multiplicative factor $Z(2\beta)$ on passing from fermions to bosons. The cancellation of its log and derivatives proves canonical difference invariance.

For the maxima, `excess` explicitly takes **odd minus even** in temperature. The first law gives

$$
\frac{d}{dT}(U_--U_+)=-\Delta C,
\qquad
\frac{d}{dT}(S_--S_+)=-\frac{\Delta C}{T}.
$$

For the rational and Gaussian gases, $\Delta C<0$ below the reversal temperature and $\Delta C>0$ above it. Both excesses therefore have a strict global maximum there.

## Scope of the statements

- The rational and number-field gas domains are $\beta>1$, equivalently $0<T<1$. The series identities are asserted on their convergence domains. Lean's totalized functions outside those domains have no thermodynamic interpretation here.
- A nonempty finite spectrum is considered for all $\beta>0$. The empty spectrum has no odd states. With one prime, the sector heat capacities agree identically.
- `ReversalAt` gives a zero and the strict sign on both entire sides. `CriticalTemperature.unique` excludes all other physical zeros. `AtLeastReversals` and `ThreeReversals` exhibit disjoint intervals with opposite endpoint signs and a zero in each. They give lower bounds on the count.
- The simple-pole law assumes $c>0$, $\kappa>0$, and $(\beta-c)Z(\beta)\to\kappa$ from the right. Then $2c>c$ is inside the convergence domain. The regular-variation theorem assumes the ratio limit instead and makes a sign assertion only for $\alpha\ne1/2$.
