# The local different bound at every rational prime

`TaylorGalois/LocalDifferent/Generic.lean` generalizes the checked prime-three proof in `Proof.lean` to every rational prime. Its upstream source, Apache-2.0 license and original attributions are the same as those recorded in `SOURCE.md`. This general theorem is proved by the adaptation here; the reused upstream endpoint concerns the prime three.

## Parameters and mathematical changes

The internal `PrimeContext` record contains exactly a natural number and a proof that it is prime. It carries no local-field, different, ramification or existence assumption. The public theorem constructs this record from its explicit arguments `p` and `hp : p.Prime`.

The distinguished prime is threaded through the residue fields, Witt-vector construction, ramification indices and valuation expressions. The primitive-element perturbation is by `p^2*N`, preserving congruence modulo the square of every prime above `p`. The proof that this perturbation varies injectively uses primality to establish that `p^2` is nonzero.

The cubic congruence-lifting identity is replaced by a new prime-uniform lemma in `Prime.lean`. Mathlib's proved prime-binomial expansion writes

$$
(x+y)^p=x^p+y^p+p\,xyr
$$

for a suitable integral expression `r`. Taking `x=a-b` shows that, whenever `p` belongs to an ideal `I`, `m>=1`, and `a-b` belongs to `I^m`, the difference `a^p-b^p` belongs to `I^(m+1)`. This works at two as well as at odd primes. The rest of the Witt-vector lifting, local derivative estimate and global approximation arguments are reused with this variable prime.

Other changes make integer casts and the added parameter explicit, replace numeric primality/nonvanishing proofs by the corresponding consequences of `hp`, and remove two redundant normalization steps. `generic.patch` records the complete change from the checked prime-three proof. The existing prime-three and prime-five sources remain unchanged.

## Public scope and validation

The public statement `TaylorGalois.Tail.local_different_bound` in `TailLocalDifferent.lean` accepts an arbitrary prime `p`, a number field `K : Type`, and `P` in the actual `primesOverFinset` above `p`. It proves

$$
\delta_P\le e_P+e_Pv_p(e_P)-1,
$$

where `delta_P` is the exponent of `P` in `differentIdeal ℤ (𝓞 K)` and `e_P = P.ramificationIdx ℤ`. It retains no extra parameter-record or local-different hypothesis. The field-universe restriction matches the upstream endpoint.

The entire generic source and public wrapper were compiled against Lean 4.33.1 and the pinned Mathlib revision. Their transitive axiom audits returned only `propext`, `Classical.choice` and `Quot.sound`. `provenance_prime.json` records the exact adapted sources and their hashes. The prime-uniform adaptation retains some inherited deprecation and style warnings. The normal project build and declaration audit include all proof modules.

The same transitive axiom audit also passed for the new derivative-witness bound, the actual prime-power root-field discriminant surplus, the coefficient-prime-three root-field bound with zero additive surplus, and the finite bounded-exception summation lemma. Their exact declaration names are recorded in `project_verified_endpoints`. These application statements are proved in their own project modules; they are not additional premises of the generic local theorem.
