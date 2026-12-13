# Local different above three

This slice is vendored from [tianyipeng/fermats-last-theorem](https://github.com/tianyipeng/fermats-last-theorem) at revision `9e5f05a13048588eeef806e16f4cb2161801bc8a`, under Apache-2.0. The exact source paths and SHA-256 hashes are recorded in `provenance.json`. Upstream LICENSE, NOTICE, and ATTRIBUTION.md are preserved alongside this record; the proof retains its embedded original copyright notices.

The source proof uses only Mathlib and P2M.Util. Its local completion, Witt-vector, residue-generator, derivative, and trace arguments are included in the vendored proof, rather than assumed as external mathematical hypotheses. P2M.Util supplies elaboration/scoping commands and aliases; it adds no logical axioms or external proof evaluator.

## Adaptation

The upstream `import Mathlib` is replaced by explicit imports in `Imports.lean`. Unused generated absolute-Galois and Laurent-series notation is removed. Small compatibility changes name subtype-unit and bijectivity proofs before rewriting, make an integer type-tag coercion explicit, and supply the completion-integer topological-ring instance through its underlying subring. `port.patch` records all proof-file changes. No theorem statement or mathematical hypothesis was changed.

## Scope and verification

The unconditional endpoint bounds the exponent of a prime ideal above three in the different by `e + e * padicValNat 3 e - 1`. Its field argument has universe `Type`, matching the upstream endpoint. The public theorem `TaylorGalois.Tail.local_different_three_bound` uses the current `P.ramificationIdx ℤ` API.

The adapted source and wrapper were compiled against Lean 4.33.1 and the repository's pinned Mathlib revision in an isolated scratch build. The endpoint's transitive axiom audit returned exactly `propext`, `Classical.choice`, and `Quot.sound`. The source contains no `sorry`, new axiom, `admit`, `native_decide`, `implemented_by`, or `unsafe` declaration. Project-path rebuilding and the repository-wide declaration audit are performed by the normal verification workflow.
