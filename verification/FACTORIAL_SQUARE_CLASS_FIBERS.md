# Exact multiplicities of consecutive-product square classes

The elementary square-class multiplicity argument used in
[Weinbaum, Proposition 4.20](https://arxiv.org/html/2610.26873v2)
is implemented for actual finite sets of integers. The formalization
also gives explicit uniform power bounds, a lower bound on the number
of distinct square classes, and density zero for every fixed class.
These estimates now feed the checked elementary character-amplification
argument for positive even shifts. The square-discriminant density-zero
endpoint and the final full Galois-frequency wrapper have passed their
individual Lean checks. See [FACTORIAL_SHIFT_DENSITY](FACTORIAL_SHIFT_DENSITY.md)
for the proof and [VALIDATION](VALIDATION.md) for the gate record.

Write

\[
P_{s,h}(n)=(n+s+1)\cdots(n+s+h),\qquad
C_{s,h,D}(X)=\#\{0\le n\le X:DP_{s,h}(n)\text{ is a square}\}.
\]

The parameters are natural numbers with `h,D>0`. The product is
`(n+s+1).ascFactorial h`. The statements do not require `D` to be squarefree.

## Exact finite bounds

[FactorialShiftSquareClassFibers](../TaylorGalois/FactorialShiftSquareClassFibers.lean)
proves

\[
C_{s,h,D}(X)\le\tau(Dh!)\lfloor\sqrt{X+s+1}\rfloor.
\]

If `x=b²d`, with `d` squarefree and `b>0`, and `D(x)_h` is a square,
then `d|Dh!`. For a prime `p|d`, either `p|D` or `p` divides another
term `x+i`, `1≤i<h`. Since `p|x`, the latter forces `p|i`, hence
`p|h!`. The proof cancels the nonzero square multiplier by divisibility
of powers, then parameterizes each first term by `(d,b)`. The bound
on `b` is the integer square root of `X+s+1`.

[FactorialShiftSquareClassBound](../TaylorGalois/FactorialShiftSquareClassBound.lean)
keeps only squarefree divisors and proves

\[
C_{s,h,D}(X)\le2^{\omega(Dh!)}\lfloor\sqrt{X+s+1}\rfloor.
\]

The injection sends a squarefree divisor to its set of prime factors.
The same module proves, for `Q>0` and every natural number `k`,

\[
2^{k\omega(Q)}\le2^{k2^k}Q.
\]

Split the prime factors at `2^k`: there are at most `2^k` smaller
ones, and the product of the larger ones divides `Q` and is at least
`2^{k\#\{p\mid Q:p\ge2^k\}}`.

Consequently, whenever `D≤(X+s+h)^h`, the uniform estimate is

\[
C_{s,h,D}(X)^{2k}
\le2^{(2k)2^{2k}}h!(X+s+h)^{h+k}.
\]

For fixed `h`, larger `k` give exponent `1/2+h/(2k)`. The theorem is
an exact inequality in natural-number powers, with no unspecified
constant depending on `D`. Its specialization `k=2h` is

\[
C_{s,h,D}(X)^{4h}\le K_h(X+s+h)^{3h},\qquad
K_h=2^{(4h)2^{4h}}h!.
\]

## Distinct classes

[FactorialShiftSquareClassCount](../TaylorGalois/FactorialShiftSquareClassCount.lean)
chooses a squarefree representative `productClass s h n` of the
actual integer `P_{s,h}(n)`. It proves positivity, the square-class
identity and the degree-`h` envelope. For every finite `S⊆{0,…,X}`,
put `R=card {sf(P_{s,h}(n)):n∈S}`. Then

\[
|S|^{4h}\le R^{4h}K_h(X+s+h)^{3h}.
\]

The proof sums the fibers and bounds their maximum. The displayed
inequality implies at least a constant times `X^{1/4}` distinct classes
when `|S|` is proportional to `X`. This is an interpretation of the
exact bound. The uniform comparison actually used in the density proof is
proved in
[FactorialShiftSquareClassGrowth](../TaylorGalois/FactorialShiftSquareClassGrowth.lean):
for fixed `d,C,k` and `h>0`, eventually every `S⊆{0,…,X}` with `X≤d*|S|`
has more than `C*(Nat.log 2 X+1)^k` distinct representatives. This follows
directly from the integer-power bound and the proved domination of every
fixed logarithmic power by `X`.

[FactorialShiftSquareClassCharacters](../TaylorGalois/FactorialShiftSquareClassCharacters.lean)
casts the representatives to a finite set of squarefree integers without
changing cardinality. It proves their height bound and the actual
quadratic-character tests forced by square discriminants. The argument
uses the integer-valued Jacobi characters already defined in
`CountFieldCorr`; primitive Dirichlet-character packaging is unnecessary.

[FactorialShiftSquareClassEquiv](../TaylorGalois/FactorialShiftSquareClassEquiv.lean)
also proves the exact equivalence
`productClass s h n = productClass s h m` if and only if
`P_{s,h}(n)*P_{s,h}(m)` is a square. Thus the chosen representatives
detect actual positive integral square classes.

## Fixed classes and the principal case

[FactorialShiftSquareClassDensity](../TaylorGalois/FactorialShiftSquareClassDensity.lean)
proves that the frequency tends to zero for every fixed positive `D`.
The endpoint uses the project's `Frequency.freq`, whose count starts
at degree three. The bound is a constant divided by `sqrt X`.

Taking `D=1` shows that square values of `P_{s,h}` form a density-zero
set. A density proof can discard this principal class without needing
the stronger Erdős–Selfridge theorem excluding every individual
perfect-power value. This works for every `h>0`, including `h=1`,
when square values do occur. The new amplification argument permits the
principal parameter `D=1` in its finite family, so this separate
fixed-class result is not needed to remove it in the completion.

## Role in the density mechanism

The actual discriminant-pair computation in
[FactorialShiftDiscriminantPairs](../TaylorGalois/FactorialShiftDiscriminantPairs.lean)
gives quadratic-residue constraints on the same products. The uniform
family estimate is now proved in
[FactorialShiftCharacterPolylog](../TaylorGalois/FactorialShiftCharacterPolylog.lean).
For parameters bounded by `A*X^h`, products of `2*h+1` distinct test primes
turn the elementary complete-period correlation bound into a fixed
logarithmic-power bound on the family size. That upper bound contradicts
`eventually_many_productClasses` for every set of positive upper density
with the required common prime interval.

[FactorialShiftSquarePairSparsity](../TaylorGalois/FactorialShiftSquarePairSparsity.lean)
and [FactorialShiftSquareDiscriminantDensity](../TaylorGalois/FactorialShiftSquareDiscriminantDensity.lean)
carry out this contradiction for the actual shifted polynomial
discriminants. The prime number theorem supplies the common prime count;
the separate elementary amplifier supplies the uniform character-family
bound. No character-sum or zero-density estimate is added as an axiom.

The full proof and its relation to Weinbaum's zero-density route are in
[FACTORIAL_SHIFT_DENSITY](FACTORIAL_SHIFT_DENSITY.md). Check status and
source revisions belong to [VALIDATION](VALIDATION.md).
