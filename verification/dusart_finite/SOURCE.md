# Finite Dusart prime interval: source and scope

The files in `TaylorGalois/DusartFinite/` adapt the unconditional finite
prime ladder in [IEANTN pull request #415](https://github.com/teorth/IEANTN/pull/415),
pinned at revision `76d46d717cc0b32ce3f303d683d663336e384e40`.
The verifier and ladder are by **Joshua Pinckard**, and the interval vocabulary
is by **Terence Tao**. Their original copyright headers and namespaces are
retained. The Apache-2.0 license is copied byte for byte into this directory.

## Exact mathematical conclusion

For every real number `x` with

\[
89693\le x<110007371,
\]

the adapted ladder supplies a natural prime `p` such that

\[
x<p\le x+\frac{x}{(\log x)^3}
     =x\left(1+\frac1{(\log x)^3}\right).
\]

The wrappers in [DusartFinite.lean](../../TaylorGalois/DusartFinite.lean) are
`TaylorGalois.Primes.DusartFinite.exists_prime` and
`TaylorGalois.Primes.DusartFinite.exists_prime_mul`.
These concern every real `x` in the interval, including nonintegral points.
The upper endpoint is strict. No conclusion at or above `110007371` is
asserted by these theorems.

This is a finite part of Dusart's Proposition 5.4, *Explicit estimates of
some functions over primes*, Ramanujan Journal 45 (2018), 227–251,
[doi:10.1007/s11139-016-9839-4](https://doi.org/10.1007/s11139-016-9839-4).
Neither mathematical nor formalization priority is claimed for this port.

## What is included

The upstream sources are:

- `IEANTN/Vocabulary/PrimeGaps.lean`;
- `Solutions/Dusart2018Prop54.v1/Pocklington.lean`;
- `Solutions/Dusart2018Prop54.v1/Ladder01.lean` through `Ladder16.lean`.

The 26,502 prime witnesses are divided into sixteen shards. The verifier
proves its modular-exponentiation and Pocklington checks sound, certifies
small primes by a finite bitmask, and proves a rational upper bound for the
logarithm. Its prime-step inequalities and monotonicity theorem imply
coverage of every real point between the endpoints. Each shard's data are
accepted by ordinary Lean kernel reduction through the proved checker.
No native evaluation axiom or external arithmetic oracle is used.

The source port changes module import paths and splits each shard's
monolithic Boolean assertion into seventeen independent kernel checks on
its existing chunks. Their proved equalities then assemble the original
`checkChunks` assertion. Sequential elaboration (`Elab.async false`) keeps
the checks within the pinned compiler's memory budget. No certificate data
are changed. Every adaptation is included in `port.patch`.
The independent local wrapper joins the sixteen intervals; it does not
weaken their mathematical conclusion.

## What is excluded

The upstream `LargeRange.lean`, `Solution.lean`, and analytic conclusion
nodes are not imported. The upstream final theorem has explicit assumptions
`ButheNumerics.v1.eq_6_2`, `BKLNW.v2.table8_psi_bound_above`, and
`FKS.v3.psi_classical_bound`. Their presence is why a proof of that
implication, even with only standard logical axioms, is not an unconditional
proof of Dusart's full infinite range. Our finite endpoint has none of those
assumptions.

## Reproduction and provenance

Run

```sh
python3 verification/dusart_finite/check.py
lake build TaylorGalois.DusartFinite
```

The provenance checker verifies the complete source mapping and SHA-256
hashes, reverses the recorded adaptation in a temporary directory, and
compares the reconstructed files with both the exact upstream SHA-256
digests and Git blob identifiers. The zero-context unified patch is applied
with `git apply --reverse --unidiff-zero`; reconstructed source hashes
check every byte independently of patch context. The retained upstream
license is checked against its original Git blob as well.

The checked toolchain is the repository's pinned Lean and Mathlib versions;
the upstream source used Lean 4.34.0-rc2. Compilation, transitive axiom audit,
and integration evidence are recorded separately in the repository's
[validation record](../VALIDATION.md).
