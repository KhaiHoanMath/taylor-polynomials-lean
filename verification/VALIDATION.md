# Validation record — 13 December 2026

All checks below passed for the completed continuation update. This records
checked sources and proof dependencies. The [coverage report](DECEMBER.md)
records the exact mathematical scope and the work still remaining.

## Pinned environment

| Component | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Siegel–Walfisz development | `BombieriVinogradov` at `7a1748306e026825ed6a5555516cc2f28989b2ac` |
| Prime-three local-different source | `tianyipeng/fermats-last-theorem` at `9e5f05a13048588eeef806e16f4cb2161801bc8a` |

The remaining analytic dependency revisions and their source attribution are
recorded in [NOTICE.md](NOTICE.md) and the Lake manifest.

## Results

| Check | Result |
| --- | --- |
| `python3 verification/check_imports.py` | All 687 project source modules are imported exactly once |
| `python3 verification/check_analytic_sources.py` | Verified 753 analytic source files and four pinned repository revisions |
| `python3 verification/check_local_different.py` | Verified five adapted local-different source files and their attribution records |
| `lake build` | Passed; 5,706 build jobs |
| `lake env lean verification/Audit.lean` | Passed; 17,668 declarations, including 15,501 theorem declarations, in 688 modules |
| `lake env lean verification/Statements.lean` | Passed |
| `lake env lean verification/Examples.lean` | Passed |
| `python3 verification/check_tables.py` | Passed |
| `python3 verification/generate_uniform_witnesses.py` | Reproduced both generated Fourier source files byte for byte |
| `python3 verification/generate_half_blocks.py` | Reproduced all 15 generated half-integral certificate source files byte for byte |
| `git diff --check HEAD` | Passed |

The audit's module count includes the root `TaylorGalois` aggregate in addition
to the 687 source modules beneath `TaylorGalois/`. Declaration counts include
private and generated declarations and finite certificates; they are not counts
of distinct mathematical results.

The complete transitive axiom set reported by Lean was:

```text
[Quot.sound, Classical.choice, propext]
```

The audit rejects every other axiom, including `sorryAx`. It checks all project
declarations by their module of origin, including the entire Schinzel proof and
the newly imported prime-distribution theorem as used by the project.

`UniformPNT`, `PolylogPrimes`, the generic signed irreducibility criterion,
both positive-`N=1` and signed frequency formulas, uniform large-gap
irreducibility for every positive multiplier, and the multiplier-two
and multiplier-four group classifications for every positive even index
have proofs with no remaining analytic,
irreducibility, or Galois-group input. The precise field and parameter
conditions remain visible in their types. The multiplier-three/index-four
classification for every degree at least two and the stated multiplier-eleven
result are also complete. Actual averaged divisor discrepancies decay faster
than every power through `floor(n/2)+floor(n/2000)`, including certified positive
laws on every alphabet of at least 26 letters and uniform laws from 35.
The half-integral results through degree 1,036,784 are checked without
external mathematical assumptions.
`FourPrimeEstimate` and the eventual-symmetry hypotheses for the remaining
larger multipliers are still mathematical hypotheses; an axiom audit does
not discharge them.

The prime-three local-different proof is an attributed compatibility port.
The prime-five theorem is a separately checked adaptation of that proof, not
an upstream theorem silently assumed at another prime. The recorded source
hashes and patches identify both versions exactly; see
[local_different/SOURCE.md](local_different/SOURCE.md) and
[local_different/FIVE_ADAPTATION.md](local_different/FIVE_ADAPTATION.md).
Both theorems and their actual-field applications are included in the complete
transitive axiom audit above.

The build replays style warnings from the pinned upstream analytic sources
and the attributed local-different proof.
These do not concern missing proofs or additional axioms. The local full build
was serialized; the final aggregate and audit used a 7,500 MB memory limit.
All generated certificate files were rebuilt through Lake, in addition to
their earlier individual compilation checks.

## Earlier analytic kernel replay

The preceding analytic update, commit
[`e0a3afd`](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/e0a3afd6cffef72faffd990d05fa6252342911b6),
additionally ran

```bash
lake env leanchecker --fresh -v TaylorGalois.LogSavingComplete
```

It completed successfully with `CHECKS COMPLETE`, replaying the safe
declarations in the analytic import closure in a fresh Lean kernel environment.
The analytic pins and this proof closure are unchanged by the current update.
The pinned analytic proof sources were also rebuilt through Lake. The
transitive-axiom audit of `BombieriVinogradov.SiegelWalfisz.siegel_walfisz` and
the assembled logarithmic-saving conclusions reports only the three standard
axioms listed above. This records the proof closure actually used here.

## Examples and finite arithmetic

The Lean examples include the existing multiplication-table certificates and
invalid-input rejection checks. New examples exercise the positive-family
classification for first, even and odd indices; a generic signed degree outside
the power-of-two subfamily; the signed linear case; rejection of both signed
degree-six exceptions; and the uniform Fourier theorem for an interval of
length one million. The present update adds a large-gap example with terminal
coefficient 36, a noncoprime irreducible core and rejection of the corresponding
full section, the multiplier-two and multiplier-four group criteria including
an index divisible by nine, and a full symmetric binomial group at degree
1,000,001. The latest examples also cover the multiplier-three/index-four
degrees 2, 4, 6 and 8, rejection of odd degrees, the multiplier-eleven degree
8 case, the exact-valuation branches `v₃(k)=1` and `v₅(k)=1`, and an index
divisible by 25. Both coprime and noncoprime degrees are checked above
the explicit sufficient cutoffs.

The uniform Fourier witnesses use exact integer square-root bounds. Their
inequalities and divisor/shift sums are checked by Lean kernel reduction. The
Python generator only proposes the witness integers. The earlier reduced
half-integral certificates cover 45,000 admissible numerator/degree pairs
below degree 3000. The new extension uses 73 degree blocks, 10,540
smooth-difference prime pairs with disjoint endpoints within each block and
residue collection, and 2,708 short-window prime entries. Its primality
verifier is proved sound using a kernel-checked finite divisor-covering
lemma. The numerical checks use `decide +kernel`, with no `native_decide`.
Both prime-unit and polynomial-weight conclusions are proved through degree
1,036,784; the infinite reduced-cutoff range remains outside these certificates.

The independent Python checks verify:

- 28 central full-cycle witnesses by polynomial gcd;
- 2,000 modulo-three and 600 modulo-five quotient tests and both tail bounds;
- 60 Catalan squarefree-reduction checks;
- 25 Catalan packets covering degrees 33 through 17,325;
- four exact discriminants and their listed inertia primes;
- both degree-six factorization types `(1, 2, 3)`;
- the degree-ten reciprocal factorization type `(1, 2, 7)` modulo 29.

These calculations supplement the kernel proofs. No external computation is
accepted as a Lean proof. GitHub Actions repeats the source coverage, source
provenance, witness reproduction, full build, axiom audit, statement, example
and finite-table checks.
