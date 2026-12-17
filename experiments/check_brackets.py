"""Read the four Lean brackets and independently evaluate their endpoints with Arb."""

import re
from fractions import Fraction
from pathlib import Path

from fields import character
from flint import acb_series, arb, ctx

ROOT = Path(__file__).resolve().parents[1]
TEXT = (ROOT / "PrimonParity/UniquenessQ.lean").read_text()
ctx.dps = 90
ctx.cap = 3


def endpoint(model, name):
    block = TEXT.split(f"def {name} : Model → ℝ", 1)[1].split("\n\n", 1)[0]
    parts = re.search(rf"\.{model} => (\d+) / 10\^(\d+)", block)
    return Fraction(int(parts[1]), 10 ** int(parts[2]))


def check(model):
    c = character(-4) if model == "gaussian" else None

    def z(s):
        return s.zeta() if c is None else s.zeta() * s.dirichlet_l(c)

    def g(t):
        s = acb_series([arb(t.numerator) / t.denominator, 1])
        m = z(2 * s) / z(s) ** 2
        result = 2 * ((1 + m) / (1 - m)).log()[2]
        assert result.imag.contains(0)
        return result.real

    lo, hi, tlo, thi = [
        endpoint(model, name) for name in ("lower", "upper", "tempLower", "tempUpper")
    ]
    assert 1 < lo < hi and 0 < tlo < 1 / hi < 1 / lo < thi < 1
    assert hi - lo == Fraction(1, 10**43) and thi - tlo == Fraction(1, 10**42)
    x, y = g(lo), g(hi)
    assert x > 0 and y < 0
    assert min(x.rel_accuracy_bits(), y.rel_accuracy_bits()) > 128
    print(model, "g(lower)", x.str(42), "g(upper)", y.str(42))


if __name__ == "__main__":
    check("rational")
    check("gaussian")
