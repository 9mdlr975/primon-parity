"""High precision discovery checks. Lean does not import this output."""

from itertools import pairwise

from mpmath import mp
from sympy import kronecker_symbol, primerange

mp.dps = 64
TOL = mp.mpf("1e-50")


def check():
    """Compare the potential formula against direct gap differentiation."""

    def mass(s):
        return mp.zeta(2 * s) / mp.zeta(s) ** 2

    def potential(s):
        return -mp.log(mass(s))

    def gap(s):
        return mp.log((1 + mass(s)) / (1 - mass(s)))

    def curvature(s):
        u = potential(s)
        return (
            mp.coth(u) * mp.diff(potential, s) ** 2 - mp.diff(potential, s, 2)
        ) / mp.sinh(u)

    for s in map(mp.mpf, ["1.0001", "1.4", "1.66898", "2", "3.7", "10"]):
        assert abs(curvature(s) - mp.diff(gap, s, 2)) < TOL
        assert abs(gap(s) - 2 * mp.atanh(mp.exp(-potential(s)))) < TOL
        assert abs(gap(s) - mp.log(mp.coth(potential(s) / 2))) < TOL
        print("Q", s, mp.nstr(curvature(s), 48))

    s = mp.mpf(32)
    primes = list(primerange(2, 1000))
    assert (
        abs(potential(s) - 2 * mp.fsum(mp.atanh(mp.power(p, -s)) for p in primes)) < TOL
    )
    assert abs(mass(s) - mp.fprod((1 - p**-s) / (1 + p**-s) for p in primes)) < TOL

    b = mp.findroot(curvature, ("1.6", "1.7"), solver="anderson")
    assert abs(curvature(b)) < TOL
    print("beta*", b, "T*", 1 / b)
    print(
        "stationary curvature",
        mp.findroot(lambda s: mp.diff(gap, s, 3), ("2", "2.2"), solver="anderson"),
    )


def finite(energies, b):
    u = v = w = 0
    for e in energies:
        t = b * e
        u += 2 * mp.atanh(mp.exp(-t))
        v += e / mp.sinh(t)
        w += e**2 * mp.cosh(t) / mp.sinh(t) ** 2
    return (mp.coth(u) * v**2 - w) / mp.sinh(u)


def truncations():
    energies = []
    last = mp.mpf(4)
    for k, p in enumerate(primerange(2, 60), 1):
        energies.append(mp.log(p))
        if k == 1:
            assert abs(finite(energies, 1)) < TOL
            continue

        def g(s):
            return finite(energies, s)

        assert g(1) > 0 and g(4) < 0
        b = mp.findroot(g, (1, 4), solver="anderson")
        assert 1 < b < last and abs(g(b)) < TOL
        last = b
        print("k", k, p, mp.nstr(g(1), 8), mp.nstr(b, 48), mp.nstr(1 / b, 48))


def generalized():
    energies = list(map(mp.log, [2, 4] + [256] * 10))

    def gap(s):
        m = mp.fprod(mp.tanh(s * e / 2) for e in energies)
        return mp.log((1 + m) / (1 - m))

    samples = [mp.log(1 / mp.mpf(t), 2) for t in ("0.48", "0.45", "1/3", "0.25")]
    for j, b in enumerate(samples):
        g = finite(energies, b)
        assert g * (-1) ** j > 0 and abs(g - mp.diff(gap, b, 2)) < TOL
    for a, b in pairwise(samples):
        root = mp.findroot(lambda x: finite(energies, x), (a, b), solver="anderson")
        assert a < root < b
        print("generalized beta", mp.nstr(root, 48), "T", mp.nstr(1 / root, 48))


def quadratic(D):
    """A sign scan, which can miss pairs of roots between sample points."""
    chi = [int(kronecker_symbol(D, i)) for i in range(abs(D))]

    def z(s):
        return mp.zeta(s) * mp.dirichlet(s, chi)

    def gap(s):
        return 2 * mp.atanh(z(2 * s) / z(s) ** 2)

    def g(s):
        return mp.diff(gap, s, 2)

    points = list(
        map(
            mp.mpf,
            [
                "1.01",
                "1.2",
                "1.4",
                "1.6",
                "1.8",
                "2",
                "2.25",
                "2.5",
                "3",
                "3.5",
                "4",
                "5",
                "6",
                "8",
                "12",
                "20",
            ],
        )
    )
    a = points[0]
    va = g(a)
    for b in points[1:]:
        vb = g(b)
        if va * vb < 0:
            root = mp.findroot(g, [a, b], solver="anderson")
            assert a < root < b and abs(g(root)) < TOL
            print("D", D, "beta", mp.nstr(root, 48), "T", mp.nstr(1 / root, 48))
        a, va = b, vb


if __name__ == "__main__":
    check()
    truncations()
    generalized()
    for d in [-4, -3, 5, -23, 8, -7, 12, 13, 17, -8, -11]:
        quadratic(d)
