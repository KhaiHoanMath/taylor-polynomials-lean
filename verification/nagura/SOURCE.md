# Nagura prime interval source

`TaylorGalois/FactorialNagura.lean` adapts the complete public proof submitted
by `ameghrao` to the Open Proof Network. The upstream source is pinned at
revision `0f4918bc3e35f6e7f70be8d8cc917694577b4995`:

- [Proof.lean](https://github.com/thisisanameforsure/open_proof_network_graph/blob/0f4918bc3e35f6e7f70be8d8cc917694577b4995/targets/erdos-849/nodes/variant-3969f1f7--h2--h1--h4--h2--h3--h2--h1/Proof.lean)
- [Upstream attestation 002212](https://github.com/thisisanameforsure/open_proof_network_graph/blob/0f4918bc3e35f6e7f70be8d8cc917694577b4995/attestations/002212.json)
- [Proof page](https://openproofnetwork.org/nodes/erdos-849/variant-3969f1f7--h2--h1--h4--h2--h3--h2--h1/)

The mathematical statement is Nagura's theorem: every integer `x ≥ 25`
admits a prime `p` with `x < p` and `5*p < 6*x`. Its elementary proof uses
factorial ratios, Stirling bounds, explicit Chebyshev bounds, and a finite
prime chain. The finite range is evaluated by Lean's kernel through proved
Boolean checkers; it uses no native evaluation axiom.

The port narrows the Mathlib imports, removes the unused upstream `Context`
import, introduces namespace `TaylorGalois.Factorial.Nagura`, renames the
public interval theorem to `exists_prime_between`, and exposes the four
factorial logarithm estimates `log_fact_ge`, `log_fact_le`, `fl_lower`, and
`fl_upper`. Resource options and this attribution header were added. Sequential elaboration
(`set_option Elab.async false`) is required for reliable ordinary-kernel
reduction of the large primorial certificate on the pinned toolchain. The
upstream `Context` contains an unrelated unproved Schoenfeld statement;
the complete Nagura proof does not use it, and that file is not imported
or included here.

The source is Apache-2.0. The upstream license and notice are retained as
`LICENSE` and `NOTICE` in this directory. Upstream third-party notices
contain no separate exception for the copied Nagura source.

The port was checked directly with the project's pinned Lean 4.33.1 and
Mathlib toolchain before use by the Mittag--Leffler prime-window bridge.
The repository-wide build and axiom audit provide the final integrated
verification record.

`provenance.json` records the exact upstream/adapted SHA-256 digests and
Git blob identifiers. `port.patch` records every port change. Run
`python3 verification/check_nagura.py` to reverse the patch in a temporary
directory and verify the reconstructed source, retained license, and notice.
