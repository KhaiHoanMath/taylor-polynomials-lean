# Remaining analytic inputs — source review, 15 December 2026

This note records why the remaining two quantitative inputs are still
displayed as unfinished. It is a source review of candidate libraries,
not an additional Lean verification gate. No theorem from an unverified
external dependency was added to the project on the strength of this review.
The successful imported proof ports and their replayed provenance checks
are documented separately in [VALIDATION](VALIDATION.md).

## 1. The progression estimate and its fixed numerical onset

The completed endpoint
[`group_at_threshold_of_progression_estimate`](../TaylorGalois/NumericalLossTheta.lean)
requires the explicit estimate for the actual sum

\[
\left|\theta(x;Q,r)-\frac{x}{\varphi(Q)}\right|
 <\frac{x}{160\log x}
\]

on the piecewise BMOR domain. Every implication from this estimate to the
original numerical Galois conclusion, including the applicability-domain
proof, is now supplied. See [NUMERICAL_LOSS_THETA](NUMERICAL_LOSS_THETA.md).

The pinned Bombieri–Vinogradov development has a proved
[`siegel_walfisz`](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/BombieriVinogradov/Assembly/SiegelWalfisz/Main.lean)
endpoint: for some positive `a`, each fixed positive `A` has a positive
constant `C` giving, for nonprincipal characters, a character-sum bound of shape

\[
C x\exp(-a\sqrt{\log x}),\qquad Q\le(\log x)^A.
\]

The relevant modulus range fits this condition with `A=2`, since
`Q≤5 log x` and `log x≥60`. However, the positive witnesses `a,C` do not
come with numerical estimates sufficient to evaluate the error at the
required onset. Eventual exponential decay alone supplies no such onset.

The lower-level
[`characterChebyshevExceptional`](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/BombieriVinogradov/Assembly/SiegelWalfisz/CharacterEstimate/ExceptionalMain.lean)
and
[`exists_exceptionalZero_siegelGap`](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/BombieriVinogradov/Proof/SiegelWalfisz/SmallModuli/SiegelExceptionalGap.lean)
interfaces retain existential positive constants as well. A completion
through these APIs therefore needs explicit character-error constants
and explicit control of the exceptional-zero contribution. Conversions
from character discrepancy to prime counts do not supply these constants.

No directly reusable unconditional proof of the required numerical
estimate was found in the inspected PNTAnd, BV or Atlas sources. A result
with a GRH premise would remain conditional and was not used as a
replacement for the unconditional target.

## 2. The unbounded short-prime-interval estimate

The analytic target is Proposition 5.4 of Pierre Dusart,
[*Explicit estimates of some functions over primes*](https://doi.org/10.1007/s11139-016-9839-4),
Ramanujan Journal 45 (2018), 227–251. It gives
`x < p ≤ x*(1 + 1/(log x)^3)` for every real `x≥89693`.
The unfinished part described here is the Lean proof of its unbounded
range at these exact constants.

The ported finite ladder proves the prime interval for every real
`89693≤x<110007371`; it is fully replayed in this project. Its application
at `x=n/2` gives the unconditional finite-range classification in
[FACTORIAL_SHARP_FINITE](FACTORIAL_SHARP_FINITE.md).

At [IEANTN PR 415](https://github.com/teorth/IEANTN/pull/415), revision
`76d46d717cc0b32ce3f303d683d663336e384e40`, the
[full Dusart theorem](https://github.com/JoshuaPinckard/IEANTN/blob/76d46d717cc0b32ce3f303d683d663336e384e40/Solutions/Dusart2018Prop54.v1/Solution.lean)
still takes three mathematical inputs:

- `ButheNumerics.v1.eq_6_2`;
- `BKLNW.v2.table8_psi_bound_above`;
- `FKS.v3.psi_classical_bound`.

The [large-range proof](https://github.com/JoshuaPinckard/IEANTN/blob/76d46d717cc0b32ce3f303d683d663336e384e40/Solutions/Dusart2018Prop54.v1/LargeRange.lean)
uses these respectively through the ranges ending at `exp 24`,
`exp 24999`, and the unbounded tail. The project's finite import does not
include this conditional continuation.

The names of the input nodes must not be mistaken for elementary
arithmetic obligations. In particular, at IEANTN revision
`4563935db55f7193adc59793fb1e29430e635130`, the
[FKSNumerics conclusions](https://github.com/teorth/IEANTN/blob/4563935db55f7193adc59793fb1e29430e635130/IEANTN/Nodes/FKSNumerics/v1/Conclusions.lean)
assert bounds for the actual relative Chebyshev error

\[
E_\psi(x)=\frac{|\psi(x)-x|}{x}.
\]

One covers `exp 2100≤x≤exp 200000`; the other covers every
`x≥exp 200000`. Their right sides have the form

\[
A\left(\frac{\log x}{5.5666305}\right)^{3/2}
\exp\left(-2\sqrt{\frac{\log x}{5.5666305}}\right),
\]

with `A=121.096` and `A=121.0360`, respectively. The
[node metadata](https://github.com/teorth/IEANTN/blob/4563935db55f7193adc59793fb1e29430e635130/IEANTN/Nodes/FKSNumerics/v1/formalization.yaml)
describes substantial analytic estimates and verified computations behind
these assertions. Proving only comparisons between their right sides
would not establish the required bounds for `ψ`. The
[FKS solution](https://github.com/teorth/IEANTN/blob/4563935db55f7193adc59793fb1e29430e635130/Solutions/FKS.v3/Solution.lean)
retains these inputs as hypotheses.

There is useful related work on explicit zeta bounds. The
[RSBounds bridge](https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/zeta-bridge/ZetaBridge.lean)
derives a finite-RH statement from the Mercuri–Mehta zeta certificates;
it would be inaccurate to label that proposition itself wholly unproved.
However, its
[integration documentation](https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/zeta-bridge/README.md)
records compatibility obstacles between the separately checked proof
halves. That external closure was not rebuilt here and is not part of
this project's evidence. Even a usable far-tail estimate would still
leave the required intervening numerical range to prove.

## Why an eventual theorem is insufficient here

Writing `x=n/2` and `L=log x`, the original second-family cutoff gives
`2m≤L³`. The sufficient Dusart interval has relative width `1/L³`,
which supplies the internal Newton-edge condition `(2m-1)p<mn`.
A fixed relative-width interval cannot handle arbitrary `m` at this
cutoff. Even a bound with width `A/L³` for a fixed `A>1` does not directly
give the required inequality near `L³=2m`, since it would require
`A<2m/(2m-1)` for all relevant `m`.

The existing eventual theorem for each fixed step supplies no numerical
bound placing its onset below `secondSharpCutoff`. The unconditional
finite classification, the previously completed unbounded steps
`2,3,4,6,12` under their stated hypotheses, and the eventual all-step
results therefore remain distinct statements. None is used to hide the
unfinished universal numerical onset.

## Additional primary-source checks

Two further apparently relevant endpoints were inspected directly on
15 December. Neither supplies a closed proof of the missing input.

- In `AxiomMath/PrimeGapsLib` at
  `1faa7b14e82ddebc2772dfb9153922f01b106477`,
  [`bombieriVinogradov_explicit`](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/NumberTheory/BombieriVinogradov.lean)
  takes `hBV : BombieriVinogradov` and concludes the existence of a
  positive constant `C`. Its quantifier over `X≥3` does not provide a
  numerical value of that constant. This endpoint therefore supplies
  neither the BMOR coefficient `1/160` nor the required fixed-onset
  lower count in the selected progression.
- In `google-deepmind/formal-papers` at
  `6fbdced1be1cb1154052f19f5ca64052e32dc819`, the particular unbounded
  [`dusart_exists_prime_Icc`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/Prime/ShortIntervalGaps.lean)
  declaration uses `megatheorem`. Its
  [elaborator](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Meta/Megatheorem.lean)
  creates a private kernel axiom and defines the public theorem from that
  axiom. The source documents this boundary explicitly. Importing this
  endpoint would add a mathematical axiom to the present project. Its
  stated interval also has width `x/(25(log x)^2)`, a different bound
  from the required `x/(log x)^3`.

These findings concern the specified endpoints and revisions. They do
not assert that every theorem in those projects has the same boundary,
or that no applicable proof could exist elsewhere. No new analytic
hypothesis or external mathematical axiom was introduced into this
continuation as a result of the search.
