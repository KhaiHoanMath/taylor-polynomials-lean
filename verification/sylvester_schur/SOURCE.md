# Sylvester–Schur source attribution

The eleven modules in `TaylorGalois/SylvesterSchur/` are an attributed
compatibility port of **Coder-Osman's** formalization of the Sylvester–Schur
theorem, from the public mathlib fork:

- Repository: <https://github.com/Coder-Osman/mathlib4>
- Commit: `33991b2bbe6c0bd192b7c789bbd0b1db33d8e456`
- Original directory: `Mathlib/NumberTheory/SylvesterSchur/`
- Original toolchain: `leanprover/lean4:v4.29.0-rc2`
- Repository toolchain for this port: `leanprover/lean4:v4.33.1`
- License: Apache License 2.0, reproduced verbatim in `LICENSE` here.

The original copyright and author headers are retained in every module.
This is a port of that independent contribution, not an original proof by
the authors of the Taylor-polynomial project. It is not represented as an
accepted upstream Mathlib theorem.

The mathematical source is Paul Erdős, *A theorem of Sylvester and Schur*,
Journal of the London Mathematical Society **9** (1934), 282–288,
<https://doi.org/10.1112/jlms/s1-9.4.282>.

The resulting theorem states that, for positive `k < n`, the product
`n*(n+1)*...*(n+k-1)` has a prime divisor larger than `k`. The code also
proves its binomial-coefficient form. The finite range through 2304 is
verified by explicit prime/interval certificates and ordinary kernel
reduction; the large range is handled by the binomial and primorial bounds.

`port.patch` records every local change, including import relocation and
compatibility repairs. `provenance.json` records both SHA-256 digests and
the original Git blob identifiers. The checker
`python3 verification/check_sylvester_schur.py` reverses the exact patch
and verifies every reconstructed upstream file and the license. The whole
project build and transitive axiom audit include all eleven modules.

The factorial-polynomial applications are separate project proofs. Their
scope is recorded in `verification/FACTORIAL_FAMILIES.md`.
