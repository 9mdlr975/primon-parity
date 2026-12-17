"""Regenerate all numeric caches in a temporary checkout and compare their bytes."""

import hashlib
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "PrimonParity"
NAMES = ["Tables", "PrimeCache", "CharacterCache", "WarmGrid", "MiddleGrid", "ColdGrid"]
COMMANDS = ["make_tables", "make_primes", "make_character_blocks", "make_prefix_grid"]


def main():
    work = ROOT / ".lake"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as temporary:
        stage = Path(temporary)
        rebuilt = stage / "PrimonParity"
        rebuilt.mkdir()
        shutil.copytree(
            ROOT / "scripts",
            stage / "scripts",
            ignore=shutil.ignore_patterns("__pycache__"),
        )
        # Keep the proof and verifier around the generated slice of PrimeCache.
        prime = (SOURCES / "PrimeCache.lean").read_text()
        start = prime.index("def primes :")
        end = prime.index("\ntheorem cache_ok")
        (rebuilt / "PrimeCache.lean").write_text(
            prime[:start] + "def primes :\n" + prime[end:]
        )
        for command in COMMANDS:
            subprocess.run(
                [sys.executable, stage / "scripts" / f"{command}.py"], check=True
            )
        for name in NAMES:
            f = f"{name}.lean"
            data = (rebuilt / f).read_bytes()
            if data != (SOURCES / f).read_bytes():
                raise SystemExit(f"Cache mismatch in {f}")
            print(hashlib.sha256(data).hexdigest(), f)
    print("PASS. All six generated files match byte for byte.")


if __name__ == "__main__":
    main()
