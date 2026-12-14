# Source and adaptation: Schur exponential polynomials

The ten modules in `TaylorGalois/SchurExponential` adapt the complete proof in
[anatoliiohorodnyk/lean-fc-proofs](https://github.com/anatoliiohorodnyk/lean-fc-proofs),
pinned at commit `83f95df1123bfdc7937bb7358bb65f658c30d554`:

[`Proofs/T_SchurTruncatedExponential_schur_truncatedExp_galoisGroup_equiv.lean`](https://github.com/anatoliiohorodnyk/lean-fc-proofs/blob/83f95df1123bfdc7937bb7358bb65f658c30d554/Proofs/T_SchurTruncatedExponential_schur_truncatedExp_galoisGroup_equiv.lean).

The original source is copyright 2025 The Formal Conjectures Authors,
licensed under Apache 2.0. Its preamble notes quasi-autoformalization
using Claude 4.0 Sonnet. The original copyright header is retained in
every adapted module, with the complete upstream [LICENSE](LICENSE).
This project does not claim authorship of the upstream proof.

## Changes

- Split the proof into ten modules in its original dependency order.
- Replace `FormalConjecturesUtil` with the required mathlib imports.
  Remove the module-system wrapper and catalogue-only attributes.
- Supply the ring-of-integers Galois-group instance explicitly in the
  Frobenius proof using `IsGaloisGroup.of_isFractionRing`.
- Remove the historical year in the final theorem's docstring.

The mathematical statements and arguments are retained. The separate
project modules `ExponentialBasic`, `ExponentialDiscriminant`,
`ExponentialRational`, `ExponentialSquareClass`, `ExponentialField` and
`ExponentialFrequency` connect the port to the existing root-action and
frequency definitions.

## Reproducibility

`provenance.json` records the revision, source and license Git blob hashes,
and SHA-256 hashes for all adapted and attribution files. `port.patch`
is a reversible patch from the original source to the ordered concatenation
of the ten adapted modules.

Run `python3 verification/check_schur_exponential.py`. The checker verifies
the local hashes, reverses the patch in a fresh temporary directory, and
checks the reconstructed upstream source's SHA-256 and Git blob hashes.
All ten modules are included in the Lean build and transitive axiom audit.
