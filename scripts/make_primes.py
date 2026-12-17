"""Generate the prime and log cache. All assertions are recomputed by Lean."""

from pathlib import Path

from make_tables import log_bounds
from sympy import primerange

P = list(primerange(2, 1200))[:192]


def write():
    data = ",\n  ".join(f"({p}, {log_bounds(p)[0]})" for p in P)
    return "def primes : List (ℕ × ℕ) := [\n  " + data + "]\n"


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[1] / "PrimonParity/PrimeCache.lean"
    text = path.read_text()
    path.write_text(
        text[: text.index("def primes :")]
        + write()
        + text[text.index("\ntheorem cache_ok") :]
    )
