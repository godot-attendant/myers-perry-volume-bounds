# Verification record

[Proof map](proof-map.md) · [Declaration index](declarations.md) · [Build and replay record](evidence/verification.json) · [Statements and axioms](evidence/statements-and-axioms.txt)

## Lean

Use Git, Python 3.10 or later, and the toolchain in [lean-toolchain](../lean-toolchain). The [Lake manifest](../lake-manifest.json) locks Mathlib and its eight transitive packages. To work from a new checkout, run the following in the project root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python scripts/verify.py --replay
```

The first command obtains the pinned dependency cache. The release builds used local copies of the pinned dependency repositories and their compiled caches. The project itself was rebuilt from source on Windows, with Lean 4.36.0 revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No dependency upgrade is needed. With an existing installation, [verify.py](../scripts/verify.py) also accepts `--mathlib` and `--lean-bin` paths. It expects the dependencies to be Git checkouts.

1. The verifier checks the toolchain revision, tracked dependency changes, Git revisions and agreement with the project manifest. It follows imports from [MP.lean](../MP.lean) and requires every project module to be reached.
2. A source scan rejects placeholders, added axioms and selected ways of bypassing the expected proof path. It checks the named lemma and theorem list against [Audit.lean](../Audit.lean). This is a textual check tailored to the declaration style in this version.
3. The verifier builds 36 modules and the umbrella file in dependency order in an empty project build directory. It uses two threads by default, treats warnings as errors and disables implicit introduction of unknown variables. Its Lean search path has the temporary build directory and dependency libraries. It does not use an earlier project build.
4. Lean prints 50 selected types and the axiom dependencies of 111 theorems and 174 lemmas. The 285 reports use only `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders. Definitions are listed separately in the index.
5. With `--replay` the verifier runs `leanchecker --fresh -v MP`. This replays the project and imported declarations in a fresh Lean environment. It uses Lean's own kernel. The cached dependencies, toolchain and platform remain part of the trust assumptions.
6. Source digests are checked again after verification. The saved report includes the verifier and input hashes, actual dependency revisions, timings, replay result and SHA-256 of the Lean output. New reports go under `.work/`. An explicit `--out` must point to a new directory. The summary is written last. The tagged v1.0.0 verifier predates this directory guard and output digest. With that version always supply a new path or use its default. Both replay runs used the identical Lean sources. Times and paths vary by host.

The [scope statement](../formalization.yaml) highlights 19 principal results. The [proof map](proof-map.md) identifies the background laws and supplementary paper calculations. Kernel checking alone cannot validate a physical model, establish historical priority or certify a Python implementation.

## Independent computations

Run from the repository root with Python's standard library. The release checks used Python 3.14.3. The programs check their own assertions or compare with the stored records. The full grid counts include repeated inputs and count tests, not distinct black holes.

```sh
python scripts/certificates.py
python scripts/charges.py
python scripts/crosscheck.py
python scripts/check_response.py --compare docs/evidence/response.json
python scripts/check_inverse.py --compare docs/evidence/inverse.json
python scripts/test_volume.py
```

| Program and record | Method and coverage |
| --- | --- |
| [certificates.py](../scripts/certificates.py) · [record](evidence/certificates.json) | Rational root brackets in dimensions 6–20, Taylor bounds on the limiting threshold, two ray crossings, 1,440 parameter cases and four finite-difference checks of the pressure derivative. The derivative comparisons allow relative error below $10^{-39}$. |
| [charges.py](../scripts/charges.py) · [record](evidence/conserved.json) | Conserved-norm thresholds and dimensional grid. Of 10,320 trials, 10,180 have positive temperature. The latter yield 5,813 strict passes, 438 static ties and 3,929 failures. The grid also checks concentration 30,540 times. |
| [crosscheck.py](../scripts/crosscheck.py) | Separate rational calculation eliminating the even-dimensional boundary parameter, with exact linearized pressure calculations in dimensional variables. |
| [check_response.py](../scripts/check_response.py) · [record](evidence/response.json) | Fixed-charge Jacobian solve for 130 signed-spin cases in dimensions 4–16. The 103 positive-temperature cases give 206 fixed-mass curvature directions. The three exact six-dimensional states are checked separately. |
| [check_inverse.py](../scripts/check_inverse.py) · [record](evidence/inverse.json) | Independent reciprocal-pair calculation. Tests cover 1,248 candidates in dimension six, 72 excluded endpoints, 144 admissible perturbations, 21,960 volume probes on 360 rows and 54 odd-dimensional small-radius cases. |
| [test_volume.py](../scripts/test_volume.py) | Exercises the CLI, boundary values, the dimensional grid, 900 extra rational inputs and a seven-dimensional example where two realizations of one aggregate have different temperatures. |

Grid trials are especially poor at finding nonstatic equality. See the [dedicated proof of three signs at one norm](../MP/Triple.lean) for an exact nonstatic tie. A rejected spin list need not rule out its aggregate values. Among the 140 grid trials without positive temperature, 43 have aggregate data also realized by a positive-temperature list.

## A precision-sensitive test

The [calculator](../scripts/volume.py) tests squared positive quantities and signs in a quadratic extension of the rationals, without converting the input to floating point. Pass decimal and fractional values as strings. A shell variable or spreadsheet stored in binary floating point can round a value before the program receives it.

```sh
python scripts/volume.py --dimension 6 --mu 18 --spin2 7 --volume "49.4999999999999999"
python scripts/volume.py --dimension 6 --mu 18 --spin2 7 --volume "49.5"
python scripts/volume.py --dimension 6 --mu 18 --spin2 7 --volume "49.5000000000000001"
```

The expected cases are `above_supremum`, `extremal` and `interior`. Only the last is attainable. All three inputs round to the same binary64 value. At the middle input $r^2=1$ and $a_i^2=2,5$ give zero temperature. The six-dimensional temperature condition $4r^3+14r>18$ distinguishes the two sides exactly.

## Manuscript

See [paper build instructions](../paper/README.md). The release PDF contains 17 pages. The source references use the version tag. Preprint numbers, versions and the overlapping prior formalizations are documented in the [literature record](literature.md). Review and cross-checks were AI-assisted. No independent human peer review is represented.
