# Three helper photons: a partial bound for heralded CZ

This is **not a solution of Frontier 93**. `Photon.successBound` proves
`P ≤ 25 / (3 + 2√2)² ≈ 0.7359313` without any restriction on helper mixing.
The requested bound is `2/27 ≈ 0.0740741`. No circuit beating it is claimed.

## What is checked

- `Boson.lean`: permanent expansion, row symmetry, total ordered mass and a bound
  for disjoint permutation orbits of collision-free output lists.
- `Optics.lean`: arbitrary finite square complex interferometer with orthonormal
  columns, independent input/output embeddings, five occupied inputs and three
  specified clicks. `ExactCZ` tests all four logical inputs and ten unordered
  signal pairs. The coordinates use Hadamard bases on both inputs and the second
  output qubit. The local basis change is explained in `main.pdf`. The proof uses
  two target amplitudes and the ten distinct four-photon minors they determine.
- `Scalar.lean`: separate real inequalities adapted from the supplied scalar
  certificate. `spill_bound` combines its two cases and proves a strict bound
  below `2/27` **assuming** the trace, compression and gain estimates. No theorem
  derives these hypotheses from `ExactCZ`. The reference reduction assumes
  monomial helper-to-click transfer and does not cover a general unitary.

## Reproduction

Use Python 3.10 or later, Elan, and the pinned Lean and Mathlib versions. With
dependencies provisioned (for a new checkout, run `lake exe cache get`), run
`python3 -B verify.py` from this directory. It checks the supplied hashes, builds,
matches every named theorem to its axiom report and replays the three modules
with `leanchecker`. The transcript records a fresh project build with cached
dependencies. To check only the files use `shasum -a 256 -c SHA256SUMS`.

For the typeset note run `pdflatex -halt-on-error main.tex` twice. Verify the
distribution hashes before regenerating the PDF, whose metadata may change.
