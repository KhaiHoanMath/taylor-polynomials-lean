# The remaining positive-margin half-integral group argument

## The unrestricted short-cycle test is closed

`TaylorGalois/HalfHighShort.lean` proves
`TaylorGalois.Primes.HalfHighShort.short_witness` under exactly these arithmetic
hypotheses:

- `2^80 ≤ n`;
- the numerator `a` is odd, expressed as `a.natAbs.Coprime 2`;
- `100 * a.natAbs ≤ n`;
- the finite exceptional-prime set satisfies `E.card ≤ n.sqrt / 10 + 6`.

It returns a prime witness with index `j`, with all of

```text
Witness a 2 n p j
3*n < 2*p
p ∉ E
4*(n-j)+7 ≤ n
j+2 ≤ n
¬ (n-j) ∣ n
n < 2*j
a+2*j = p
```

There is no condition on the prime factors of the degree. In particular,
the theorem does not assume `SmallPrimeSupport` or that `n` is prime.

The companion `short_witness_at_margin` assumes `2*C ≤ (n : ℝ)` and also
returns `(n : ℝ) + C < p`. No stronger margin such as `100*ceil(C) ≤ n` is
used. This closes the **short** clause of the inertia tests in the analytic
range, including the exact margin needed by the coefficient-unit hypothesis.
It does not by itself assert alternating containment or the full pair of
inertia tests.

### Why the complementary divisors have small cost

If `d = n-j` divides `n`, either `d ≤ sqrt(n)` or `n/d ≤ sqrt(n)`. Thus the
bad indices occur in the two images

```text
{n-d : d ≤ sqrt(n)}
{n-n/d : d ≤ sqrt(n)}.
```

Map these indices to the possible primes `p = a + 2*j` and intersect with
the prime window. Their union has at most `2*sqrt(n)+2` members. The existing
`Primes.Shift.small_set_bound` gives a prime product at most
`2^(n/1000)`, which is at most `2^(2*(n/1500))` for `n ≥ 2^80`.
This fits the exceptional-product allowance in
`Primes.HalfComposite.exists_prime_outside_cost`. That theorem selects a
high-window prime outside both the bad-divisor set and `E`.

## The remaining small-block residue estimate

The second inertia clause must treat every factorization `m*r = n` with
`2 ≤ m ≤ r`, and find an index for which neither `m` nor `r` divides `j`.
For `p = a + 2*j`, the smaller-factor condition is

```text
p ≢ a (mod 2*m).
```

The larger factor contributes only `O(sqrt(n))` excluded indices. Also, the
existing `bad_log_weight` and `logWeight_bound` estimates handle a divisor
at least 65,536 without a support assumption. The outstanding case is a
small block factor coprime to the numerator. The support hypothesis in
`HalfCompositeGroup` removes that case by forcing a common prime factor
of the block divisor and the numerator.

A sufficient additional arithmetic lemma would say that, whenever
`n ≥ 2^80`, `100*|a| ≤ n`, `2 ≤ m ≤ sqrt(n)`, and `A.card ≤ 8*sqrt(n)`,
there is a prime `p` satisfying

```text
3*n < 2*p
p + |a| + 6 < 2*n
p ∉ A
p ≢ a (mod 2*m).
```

The existing `Primes.Shift.product_away` is a residue-avoidance product
estimate on the full interval `(n,2n]`. Its current application trims
intervals of length about `n/100` at the two ends; this is where the
all-degree theorem needs `100*ceil(C) ≤ n`. It does not justify removing
the entire lower strip `(n,3n/2]` allowed by the exact `2C` margin.
The high-window prime-product estimate alone does not establish the needed
residue diversity, even for block factor two.

`PrimeSupplyAP.band_limit` does provide the required residue primes
eventually in a fixed proportional interval. Taking a common eventual
threshold over the finitely many small moduli would give the exact `2C`
margin above an unspecified universal degree threshold. That result does
not show that the threshold is at most `2^80`, so it cannot yet be joined
to the finite twin-prime certificate cover to prove the manuscript's
explicit unrestricted cutoff.

The full positive-margin group conclusion remains proved below `2^80`,
in prime degrees and the supported composite class, and in all degrees
under the additional `100*ceil(C) ≤ n` bound. The zero-margin reciprocal
and binomial group results already cover every degree at their reduced
cutoff.

## Verification

The new module compiles with the repository's pinned Lean and Mathlib,
using ordinary kernel-checked proofs. It introduces no `sorry`, new axiom,
or `native_decide` call. The individual target is:

```sh
lake build TaylorGalois.HalfHighShort
```
