# Pinned Poitou--Odlyzko proof source

The files under `TaylorGalois/Odlyzko/` are adapted from
[The FLT Project](https://github.com/ImperialCollegeLondon/FLT), revision
[`01370b013e55c83f1994af814cd31cb8fb2ef653`](https://github.com/ImperialCollegeLondon/FLT/commit/01370b013e55c83f1994af814cd31cb8fb2ef653).
They retain their original copyright and authorship headers. The upstream
Apache-2.0 license is reproduced verbatim in [LICENSE](LICENSE).

## Exact scope

This is the complete 208-module import closure of the following upstream
entry points, excluding Mathlib imports:

- `FLT.Slop.Odlyzko.ExplicitFormula.SelectedHeightHorizontalVanishing`
- `FLT.Slop.Odlyzko.ExplicitFormula.RegularizedPoitouEstimateLimit`
- `FLT.Slop.Odlyzko.TestFunction.Quadratic`

The closure contains the Dedekind-zeta, theta, explicit-formula and analytic
limit proofs used by the final estimate. The project does not assume the
Poitou inequality, a zero-free region, or GRH. In particular,
`regularizedRightVerticalLowerBound_two` proves the analytic input of
`poitouEstimate_of_regularizedRightVerticalLowerBound` for every nonzero
test-function scale.

The upstream toolchain is Lean `4.33.0-rc1` with Mathlib revision
`79d0395a1825a6264ad5d269e35e60537518955e`. This port targets Lean `4.33.1`
and the repository's Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

## Compatibility changes and reproduction

The module prefix `FLT.Slop.Odlyzko` is changed to
`TaylorGalois.Odlyzko`; the original mathematical namespaces are preserved.
The trace-pairing proof supplies the now-explicit arguments `K` and `ℂ`
to `RingHom.equivRatAlgHom`. Every change, including import rewrites, is
recorded in [port.patch](port.patch).

[provenance.json](provenance.json) records every original and adapted
source hash, the exact source-to-port mapping, the pinned revision, and
the license and patch hashes. Run

```sh
python3 verification/check_odlyzko.py
lake build
lake env lean verification/Audit.lean
```

The source checker verifies complete coverage of the vendored directory
and reconstructs every upstream file by reversing exactly the recorded changes;
the library build and transitive-axiom audit include every adapted module.

## Project contribution

The new modules `TailOdlyzkoIntegral`, `TailOdlyzkoNumerics`,
`TailOdlyzkoNumericalBound` and `TailOdlyzko` specialize the proved formula to scale `1/100`. They prove
the elementary estimate `archimedeanIntegral y ≤ 2*y²`, certify the
numerical logarithmic margin, and deduce that a totally complex number
field of degree at least `100000` has root discriminant greater than
`43/2`. Combining this with an upper bound `21^(degree+C)` gives
`degree ≤ 99999+200*C`.

These numerical constants are deliberately coarse. Their purpose is to
give a completely proved effective cutoff for the positive Taylor
families, without importing a table of discriminant bounds or a numerical
certificate as an axiom.
