# Local different above five

`TaylorGalois/LocalDifferent/Five.lean` is a separately checked adaptation of the prime-three proof in `Proof.lean`. It is based on the same upstream revision and Apache-2.0 attribution recorded in `SOURCE.md`; the upstream repository does not supply the prime-five endpoint used here.

## Mathematical changes

The adaptation changes the distinguished residue characteristic from three to five throughout the residue fields, Witt vectors, ramification indices, and valuation expressions. The primitive-element perturbation is by `25 * N`, replacing `9 * N`, so that the perturbation remains in the square of every prime above the distinguished rational prime. These substitutions leave unrelated powers, polynomial degrees, and exponent bounds unchanged.

The one genuinely cubic step is replaced by the identity

\[
a^5-b^5=(a-b)^5+ab(a^2-ab+b^2)\,5(a-b).
\]

Lean proves this identity with `ring`. If `a-b` belongs to the `m`th power of the maximal ideal, with `m >= 1`, and five belongs to that maximal ideal, both terms belong to its `(m+1)`st power. The later Witt-vector lifting argument then uses fifth-power Frobenius. Integer primality of five is obtained from `Nat.prime_five` through `Int.prime_ofNat_iff`; nonvanishing of five in characteristic zero is proved by `norm_num`.

`five.patch` gives the exact source difference from the checked prime-three proof, including the distinct namespace. The prime-three source remains unchanged. `provenance_five.json` records hashes of the adapted proof and public wrapper.

## Scope and checks

For every number field `K : Type` and every prime ideal `P` above five, the endpoint proves

```
(normalizedFactors (differentIdeal ℤ (𝓞 K))).count P
  ≤ P.ramificationIdx ℤ
    + P.ramificationIdx ℤ * padicValNat 5 (P.ramificationIdx ℤ) - 1.
```

The hypotheses contain no assumed local-different estimate, primitive generator, coefficient-ring lift, or ramification classification. The constructions supplying these objects are included in the proof. The universe restriction matches the upstream endpoint. The public API is `TaylorGalois.Tail.local_different_five_bound`.

The complete adapted source is compiled against Lean 4.33.1 and the pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, and the endpoint's transitive axiom audit returns only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, new axiom, `admit`, `native_decide`, `implemented_by`, or `unsafe` declaration is present. Some inherited API deprecation and style warnings remain; these are not proof holes.
