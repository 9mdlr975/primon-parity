# PrimonParity release certificate

**Verdict PASS.** Verified from source commit `cecfb4354be7d4409cdc766ae1e2c8fd88fde5fe`. The evidence and [proof summary](PROOF_SUMMARY.md) accompany the same source bytes. This is a local source release.

## Identity

| Component | Value |
|---|---|
| Lean | 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| SHA-256 of [source manifest](Verification/sources.sha256) | `1c0b436209a0499964b003c5c2dc1c0ac2f9e91ef378fd2c064a750b4d744352` |
| SHA-256 of [Lean manifest](Verification/lean.sha256) | `9f89538fd79baa6d573940ef3ef24cc0fed3aa783ae9e10aaa01bf535331fcfe` |

The source manifest covers the 108 files in the proof commit, including the Lake inputs, 91 Lean files, scripts and mathematical documentation. The Lean manifest restricts that list to the 89 library modules and the two standalone checks. The [evidence manifest](Verification/evidence.sha256) covers this certificate, the accompanying proof summary and all other verification records. Its own digest is excluded.

## Evidence

The project's previous build directory was moved aside. All nine pinned dependencies matched their manifest revisions. The check used the existing Mathlib dependency cache and two Lean worker threads. There were no proof resource overrides.

| Check | Result |
|---|---|
| [Clean build](Verification/build.txt) | All 89 library modules built. Exit 0, no errors or warnings. |
| [Dependency audit](Verification/dependencies.txt) | Exact standard dependency set for 72 public declarations. The audit checked 2,725 theorem declarations in all. |
| [Kernel replay](Verification/replay.txt) | 89 distinct modules replayed, matching the complete library file list. Exit 0. |
| [Rejection tests](tests/Certificates.lean) | Nine negative tests passed. |
| [Source audit](Verification/sources.txt) | No prohibited declarations, shortcuts, resource overrides, or private identifiers. All local theorem links resolve. |
| [Regeneration](Verification/regeneration.txt) | Six files match fresh generation byte for byte. |
| [Independent endpoint checks](Verification/brackets.txt) | Four Arb signs and both reciprocal inclusions confirmed. |

The [execution record](Verification/run.txt) lists the commands, tool versions and exit codes. The numerical [discovery scan](Verification/exploration.txt) and [quadratic checks](Verification/fields.txt) are supplementary. The [direct checks](Verification/observables.txt) use 155-digit differentiation of the four projected partition functions, including $T=1-10^{-48}$. None serves as a premise of a Lean theorem.

## Provenance

The counting argument in `ideal_count_sum` follows Xavier Roblot's proof of the class number limit in Mathlib's [DedekindZeta.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/NumberField/DedekindZeta.lean). The library uses Mathlib as a pinned dependency. See [historical scope](README.md#historical-scope) for the statistical-mechanics references.

## Recheck

From the repository root, verify the manifest and run the following commands after obtaining the pinned dependency cache. Python is needed only for numerical experiments and optional regeneration.

```sh
shasum -a 256 -c Verification/sources.sha256 Verification/lean.sha256 Verification/evidence.sha256
export LEAN_NUM_THREADS=2
lake build
lake env lean VerifyAxioms.lean
lake env lean tests/Certificates.lean
lake env leanchecker -v PrimonParity
```

The regression suite and the dependency audit are separate from the library. The replay checks the library in the Lean kernel against its imports. It does not count as an independent implementation of the kernel.
