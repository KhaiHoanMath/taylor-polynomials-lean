# Closing the full binomial half-integral cutoff

`HalfReducedBinomial.lean` joins three independently proved ranges:

1. The existing small and middle certificates through degree **1,036,784**.
2. The new contiguous twin-prime blocks from **1,036,785** through **2^80−1**.
3. The existing all-degree half-integral prime supply at **n≥2^80**.

There is no gap and no residual restriction on prime divisors of the degree.

## Public endpoints

For every number field `F`, every odd integer numerator `a`, and every
`n ≥ halfThreshold F a 0`, the new theorem

```lean
TaylorGalois.Binomial.half_classification_of_reduced_threshold
```

proves irreducibility and both directions of the alternating/symmetric
classification of `B ((a:F)/2) n` by the existing explicit square-class
criterion `CountField.criterion F a 2 n`. The cutoff is precisely

\[
\left\lceil\max(100|a|,R_F)\right\rceil.
\]

There is no upper bound on `n`, no primality hypothesis on `n`, and no
prime-supply hypothesis in this statement.

`HalfReducedExamples` also states the complete rational criterion, proves
full symmetry for every odd degree at least 100 at parameter `1/2`, and
proves the alternating group in every degree `n=2k(k+1)≥100`. In the last
family, `2n+1=(2k+1)^2` and `n/2` is even.

The companion endpoint
`Reciprocal.half_group_of_reduced_threshold_zero_margin` treats every
row with rational weights satisfying `u i ≠ 0` for every `i≤n`, with
zero valuation at all primes above `n`; it gives irreducibility,
alternating containment, and full symmetry in odd degree.

The endpoint `Reciprocal.half_group_of_reduced_threshold_below_two_pow_eighty`
proves the exact reduced cutoff for arbitrary margins `C≥0` throughout
every degree `n<2^80`, with no condition on the degree's prime factors.
The theorem `Reciprocal.half_group_at_linear_margin` also
removes the artificial `2^80` floor in every degree for arbitrary `C≥0`,
provided the explicit stronger margin `100*ceil(C)≤n` holds. The exact
reduced-cutoff row endpoint without that additional margin has **C=0**.
The remaining uniform sharp-margin region for positive `C` has
`2^80≤n<100*ceil(C)`, subject to the original cutoff conditions.

For polynomial weights, the remaining degree range is different and
finite. `Reciprocal.PolynomialWeights.group_at_half_appendix_bound_large`
in the module `HalfPolynomialAnalytic` derives the complete
group conclusion from the reduced appendix hypotheses whenever `2^80≤n`,
without a small-prime-support condition. Together with the existing
certificates through 1,036,784, this leaves the intermediate window
`1,036,785≤n<2^80` for the remaining uniform polynomial-weight group
statement. The existing prime-degree result and the new
`HalfCompositeGroup` support-class result already cover their stated
classes inside that window. Irreducibility is already proved in every degree.

## Why sixteen primes per block suffice

For a block `L≤n≤U`, choose `s>0` with `s²≤L`.

- Five disjoint pairs `(p,p+2)` lie in a common interval of width less
  than `6s`, with `3U<2p` and `100(p+2)+1000≤199L`.
- Six separate primes satisfy `31U<20p` and `4p≤7L`.

The first pair of inequalities puts every twin endpoint in the permitted
half-integral witness window for every numerator with `100|a|≤n`.
For `a+2j=p` and `a+2k=p+2`, the indices satisfy `k=j+1`.
Consequently, for each block factorization `m*r=n`, `2≤m≤r`, one can
retain one endpoint from each twin pair whose index is not divisible by
`m`. The five retained endpoints are distinct.

Since `s²≤L≤n=m*r≤r²`, one has `s≤r`. The primes with indices divisible
by `r` are all congruent to `a` modulo `2r`. At most three lie in an
interval of width less than `6s`. At least two of the five retained
endpoints therefore avoid both factors. This is an elementary finite
argument; it assumes no infinitude or distribution theorem about twin primes.

For the separate six primes, the complementary index `d=n-j` satisfies
`4d<n<9d`. If `d|n`, the quotient `n/d` is one of `5,6,7,8`. Each quotient
corresponds to at most one index and one prime, so at most four primes
are lost. The two surviving witnesses give irreducibility and the
required short-cycle test. The existing inertia and permutation-group
lemmas then give alternating containment and odd-degree symmetry.

`HalfTwinArithmetic.lean` proves the finite combinatorics.
`HalfTwinGroup.lean` passes the resulting witnesses to the actual Galois
group. An independent agent also reviewed the arithmetic bounds and
coverage adjacency before the final build.

## Certificate generation and trust

`verification/generate_half_twins.py --discover --emit` searches for
candidate data and writes the JSON and Lean sources. Re-emitting from
stored data requires only Python's standard library:

```sh
python3 verification/generate_half_twins.py --emit
```

The read-only `--check` mode compares every generated source byte against
the checked-in files and is suitable for the provenance CI gate:

```sh
python3 verification/generate_half_twins.py --check
```

Discovery uses SymPy's primality candidate search and factorization;
neither is trusted by the formal proof. Every prime has a recursive
Lucas certificate: a complete factorization of `p−1` and a residue of
multiplicative order `p−1`. The existing `TaylorGalois.Catalan.Seki.prime_of_lucas` checker
proves primality after modular exponentiation by squaring. All numerical
checks use `decide +kernel`; no `native_decide`, axiom, external prime
table, or trusted probable-prime result enters the theorem.

The table has **368 blocks**, **5,888 distinct endpoint/short primes**,
and **20,895 distinct primes** in their recursive certificate closure.
The 92 independent certificate modules repeat some small supporting
proofs so that they can compile independently. Each module contains four
blocks, and the largest generated source is 182 KB; this bounds the
compiler memory used by the arithmetic certificates. They contain 35,800 prime
proof declarations in total. This explicit source is approximately
10.8 MB, and its compact JSON source is approximately 1.6 MB.

The block endpoints follow `U=floor(28L/25)`, except for the final
truncation at `2^80−1`, and each next lower endpoint is the preceding
upper endpoint plus one. `HalfTwinCover.exists_block` verifies the
coverage inside Lean using a balanced finite dispatcher, so no branch
accumulates more than nine interval decisions. The data require no parameter chosen after the
numerator, degree, number field, or weights.

The checker module `SekiLucas` now imports only its required Mathlib
components; the unused `SekiBounds` dependency was removed without
changing any declaration or proof. This prevents a finite-primality
certificate from importing the Catalan analytic estimates unnecessarily.

`HalfBlockGroup` similarly imports `InertiaDouble` directly in place of
an unused polynomial-tail import. Its downstream polynomial conclusions
still import the required polynomial-tail theory explicitly.

`PrimeSupplyBudgetHalf` now imports `PrimeSupplyWeighted` directly in
place of the unused `PrimeSupplyBudgetMain` dependency. Its proofs use
the shifted-window and weighted irreducibility theory, and do not use
the separate fixed-loss sieve declarations. This is another import-only
change: every existing theorem statement and proof is preserved.
