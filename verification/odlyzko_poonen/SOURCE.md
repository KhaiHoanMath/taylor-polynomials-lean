# Pinned quantitative Mahler proof

The source slice under `TaylorGalois/OdlyzkoPoonen/` is adapted from
[Constantin Kogler's Odlyzko–Poonen formalization](https://github.com/ckkogler/odlyzko-poonen-lean)
at commit **`e79540e23d591907eed55268f1ada10340d1de69`**. It is released under
the **BSD Zero Clause license**; the exact upstream license is included here
and in the imported source directory.

The upstream project pins Lean `v4.35.0-rc2` and mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. This project remains on Lean
`v4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
Every imported proof is replayed on that existing toolchain. Original
`OdlyzkoPoonen` declaration namespaces are preserved; only module paths are
relocated under `TaylorGalois`.

## Imported mathematical scope

The principal endpoint is
`OdlyzkoPoonen.exists_uniform_quantitative_log_mahler_bound`: there are
absolute constants `c > 0` and `N ≥ 2` such that, for every monic integer
polynomial `J` irreducible over the rationals, with nonzero constant term and
no cyclotomic divisor, and every ambient degree `n ≥ N` with
`J.natDegree ≤ n`,

\[
\frac{c}{(\log n)^3}\le \log M(J).
\]

Its complete custom import closure contains 54 modules, including the
confluent determinant estimates, integer resultant lower bounds, separating
root-power prime arithmetic, a large-degree estimate, and the finite
bounded-degree Mahler gap. The imported slice also includes the three
additional modules needed for its bounded monic coefficient families.

The upstream binary probability theorems are **not** used as a substitute for
the laws in this project. The new `RandomSelectedCoordinates`,
`RandomSparseUniqueness`, `RandomNoncyclotomicAtoms`, and subsequent small-factor
modules prove the required weighted estimates for strictly positive normalized
laws on `{1,…,L}`. The cyclotomic estimate uses an independently proved
modulus-uniform Fourier gap and the existing polynomial-quotient mixing theorem.

## Exact source verification

`provenance.json` records the upstream commit, source-to-port mapping,
SHA-256 hashes of the original and adapted bytes, Git blob hashes of the
original sources, and hashes of the license and exact compatibility patch.
`port.patch` is the complete unified diff from each original file to its
adapted counterpart, including attribution headers and import relocation.

Run:

```sh
python verification/check_odlyzko_poonen.py
```

The verifier checks complete file coverage and adapted hashes, reverses the
recorded patch in a temporary directory, and checks that every reconstructed
file has exactly the recorded upstream SHA-256 and Git blob hash. It performs
no network access and does not modify project sources. To verify against an
independent checkout of the pinned commit as well, run:

```sh
python verification/check_odlyzko_poonen.py --upstream-checkout /path/to/odlyzko-poonen-lean
```

This provenance check complements the Lean build and transitive axiom audit;
it does not replace either proof check.
