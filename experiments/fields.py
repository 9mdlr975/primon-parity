"""Candidate search using truncated products, followed by independent Arb checks."""

from math import atanh, exp, gcd, log, sinh, tanh

from flint import acb_series, arb, ctx, dirichlet_char
from sympy import kronecker_symbol, primerange

ctx.dps = 65
ctx.cap = 4
WITNESSES = (1.125, 1.75, 2.375, 4)


def screen():
    """Use a cheap screen only to select candidates. It can miss or add roots."""
    primes = list(primerange(2, 10_000))

    def score(d, beta):
        u = v = w = 0.0
        for p in primes:
            chi = pow(d, p // 2, p) if p > 2 else 0
            copies = 2 if chi == 1 else 1
            energy = log(p) * (1 if chi in (0, 1) else 2)
            t = beta * energy
            u += 2 * copies * atanh(exp(-t))
            v += copies * energy / sinh(t)
            w += copies * energy**2 / (sinh(t) * tanh(t))
        return v * v - w * tanh(u)

    return [
        8 * p
        for p in primerange(3, 500)
        if p % 4 == 3
        and all((-1) ** j * score(8 * p, b) > 0 for j, b in enumerate(WITNESSES))
    ]


def character(d):
    for i in range(1, abs(d)):
        if gcd(i, d) != 1:
            continue
        c = dirichlet_char(abs(d), i)
        if c.is_real() and c.is_primitive() and c.parity() == int(d < 0):
            assert all(c(j) == int(kronecker_symbol(d, j)) for j in range(abs(d)))
            return c
    raise ValueError(d)


def series(c, x):
    """Return the second and third derivatives of the actual log ratio."""

    def z(s):
        return s.zeta() * s.dirichlet_l(c)

    s = acb_series([x, 1])
    m = z(2 * s) / z(s) ** 2
    gap = ((1 + m) / (1 - m)).log()
    return 2 * gap[2].real, 6 * gap[3].real


def verify(d, seeds):
    c = character(d)
    for j, b in enumerate(WITNESSES):
        v, _ = series(c, arb(str(b)))
        assert (-1) ** j * v > 0 and v.rel_accuracy_bits() > 150
        print("D", d, "beta", b, "g", v.str(48))

    for j, guess in enumerate(seeds):
        x = arb(str(guess))
        for _ in range(14):
            v, r = series(c, x)
            if abs(v) < arb("1e-53"):
                break
            x = (x - v / r).mid()
        delta = arb("1e-45")
        assert WITNESSES[j] < x - delta and x + delta < WITNESSES[j + 1]
        assert series(c, x - delta)[0] * series(c, x + delta)[0] < 0
        print("D", d, "beta", x.str(44), "T", (1 / x).str(44), flush=True)


if __name__ == "__main__":
    candidates = screen()
    assert 3352 in candidates
    print("Screen, D = 8p for primes p < 500 congruent to 3 mod 4", candidates)
    verify(3352, [1.38, 2.2, 2.4])
    verify(6905, [1.34, 1.93, 2.8])
    verify(-2335, [1.34, 1.93, 2.8])
