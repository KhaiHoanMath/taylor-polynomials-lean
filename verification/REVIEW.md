# Proof guide for the five main theorems

The reference is Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families*, including the revision of 13 December 2026. The [December coverage report](DECEMBER.md) records the added proofs and the remaining hypotheses; the sections below explain the five main theorem arguments. The proofs follow the conclusions of the manuscript. Several use a different argument, particularly for specialization, prime selection, alternating containment and the exceptional count. The [statement audit](Statements.lean) prints the formal hypotheses and the definitions of the bundled conclusions.

[Letters](../TaylorGalois/Letters.lean) numbers the roots by `Fin n` and transports the images to subgroups of its permutation group. This checks the cardinalities separately from the permutation identities. In degree one the alternating and symmetric subgroups coincide. The rational classification in D uses implications in that degree and gives both equivalences [from degree two onward](../TaylorGalois/InertiaAll.lean).

## A. Prescribing the splitting fields

At each stage the new coefficient must meet arbitrarily small positive bounds, including the strict ratio condition. In the pointed case the construction first reserves one negative integer root. The [simultaneous Morse argument](../TaylorGalois/HutchinsonMorse.lean) rules out both repeated critical points and collisions of critical values. This second condition matters because the argument needs a squarefree **product** of discriminants. [PrescribeDiscriminant](../TaylorGalois/PrescribeDiscriminant.lean) removes the square contributed by the derivative at the reserved root.

### Simultaneous specialization

[PrescribeFamily](../TaylorGalois/PrescribeFamily.lean) packages the new rows and the previous splitting fields into one family. A change of scale gives integral coordinates with meromorphic branches at infinity. The positive weights record the growth of the new rows. The auxiliary coordinates have weight zero and encode the field that has to remain fixed.

The key argument is in [PrescribeMoments](../TaylorGalois/PrescribeMoments.lean). Write $V$ for the product of the within-row Vandermondes and $D=V^2$ for the squarefree polynomial in the integer parameter. If one candidate permutation action persists on a set failing the sparseness condition, the two functions $MV$ and $M^2$ for an alternating moment $M$ take integral values there. The [integer-value argument](../TaylorGalois/PrescribeIntegral.lean) produces polynomial expressions $A$ and $B$ for them. Then $A^2=DB$ forces $D\mid A$. For a moment of strictly smaller growth than $V$, the polynomial $A/D$ tends to zero. Hence $M$ vanishes eventually.

If a particular transposition is missing, orient the pairs so that an interpolation product can omit that pair. The product still kills every nonidentity term and leaves a nonzero identity term. Expanding the product gives only moments of smaller growth, a contradiction. [PrescribeCriterion](../TaylorGalois/PrescribeCriterion.lean) makes the simultaneous choice possible. A set is sparse here if for each length there are intervals of that length avoiding the set within a uniformly bounded distance of every starting point. The construction uses stability under finite unions.

### Returning to the original roots

Each chosen swap fixes the other rows and all earlier roots. The [joint degree calculation](../TaylorGalois/PrescribeJoint.lean) removes a segment with maximal upper endpoint from a finite collection and computes the resulting degree factor. This proves the compositum formula with all fields inside one algebraic closure. For an exceptional section the action is the entire stabilizer of the distinguished root.

[HutchinsonSeries](../TaylorGalois/HutchinsonSeries.lean) supplies the analytic conclusions. It identifies the maximum modulus on each circle, proves the actual limit defining order zero, and gives a unique simple negative zero in each successive interval. [PrescribeFrequency](../TaylorGalois/PrescribeFrequency.lean) uses the resulting Galois actions to obtain the frequency conclusions after finite base change.

### Executable version

The [effective proposition](../TaylorGalois/EffectiveMain.lean) uses programs $B(n)$ and $q(n,k)$ with the expected accuracy $|q(n,k)-\varepsilon_n|\le 2^{-k}$. The real numbers occur only in the specification. Searching for $q(n,k)>2\cdot2^{-k}$ supplies a rational upper bound $2^{-k}<\varepsilon_n$. The [locality theorem](../TaylorGalois/PrescribeLocality.lean) proves that agreement of two inputs on degrees through $n$ and the finitely many required precisions forces agreement of all coefficients through $n$. The search for a precision depends on the approximation program.

Degree two has the direct construction $a_2=1/(4k^2)$ with $k\ge3$. In higher degrees [the search](../TaylorGalois/PrescribeSelection.lean) enumerates a coefficient and the evidence for it together. This avoids waiting forever for a certificate for a bad coefficient. The two finite certificates can use different number fields.

1. The [Morse test](../TaylorGalois/PrescribeStageTests.lean) checks root lists and the distinctness of the critical values required for the next step.
2. The [action test](../TaylorGalois/PrescribeMoves.lean) checks that the proposed images of a field generator realize the required swaps on the new rows and fix the previous roots. A distinguished rational root is excluded from the permitted swaps.

In each certificate an [integral primitive element](../TaylorGalois/PrescribeGenerator.lean) is specified by a monic integer polynomial. Its [irreducibility test](../TaylorGalois/PrescribeInteger.lean) uses a proven finite coefficient bound and monic long division. The remaining computations reduce to arithmetic in rational polynomials modulo the minimal polynomial. The proofs of soundness and completeness, followed by simultaneous specialization, show that a certificate will be found. The general enumeration may be far too slow for numerical work.

For a rational radius $R>0$ and precision $k$, [the disk approximation](../TaylorGalois/EffectiveDisk.lean) takes the truncation through degree $\max(1,\lceil R\rceil,k)$. Its complex value differs from the entire function by at most $2^{-k}$ everywhere on the disk.

### Executable frequency labels

[EffectiveLabels](../TaylorGalois/EffectiveLabels.lean) takes two rational sequences tending to $\alpha$ and $\beta$, with $0\le\alpha\le\beta\le1$. It clips the two inputs to the unit interval and truncates a recurrent enumeration of nonnegative rationals between the two endpoints at each stage. On successive factorial blocks it repeats the resulting targets. The error due to replacing the limiting endpoints by the inputs tends to zero, even if the input endpoints are sometimes reversed. Rounding cumulative sums gives a Boolean label stream with the desired cluster interval.

[EffectiveFrequency](../TaylorGalois/EffectiveFrequency.lean) passes these labels through the coefficient algorithm. One output series works over all number fields embedded in the fixed algebraic closure. The module also checks both switching reductions in §7 for convergence and for the endpoint property.

The [numbered-program development](PROGRAMS.md) now supplies the missing indexing layer. Rational numbers are encoded by integer numerators and positive denominators, polynomials by finite coefficient lists, and certificates by natural-number codes. The arithmetic, monic division and bounded irreducibility tests are primitive recursive. Certificate search is partial recursive, and the stage invariants prove its termination. [ComputableEntirePrescription](../TaylorGalois/ComputableEntirePrescription.lean) identifies the resulting computable coefficient sequence with an actual `GaloisRealization`.

[EffectiveProgramCoefficients](../TaylorGalois/EffectiveProgramCoefficients.lean) consequently proves nonsemidecidability from programs for the coefficients themselves. Neither convergence nor its failure is semidecidable, even for positive rational coefficients defining an entire function of order zero. With convergence additionally promised, neither endpoint status nor its complement is semidecidable. Every limit-computable value and interval is attained by an actual coefficient program with these analytic properties. The converse for arbitrary coefficient programs still requires a verified general Galois-recognition algorithm; the existing certificates can put roots into an auxiliary Galois field without certifying that the roots generate that whole field.

## B. Reciprocal rows

The parameter is in lowest terms and $b\ge 2$. The [threshold](../TaylorGalois/PrimeSupplyThreshold.lean) is exactly

$$
\left\lceil\max\left\{\exp(\max(60,\operatorname{lcm}(b\,\operatorname{rad}(b),6)/5)),
100\max(3,|a|,b,C+1,R_F)\right\}\right\rceil .
$$

The prime test uses the strict inequality $p>n+C$ for real $C$. Passing to the integer cutoff uses $\lfloor C\rfloor$. Only indices $0\le i\le n$ of the multiplier array enter the row.

### From valuations to a large group

A unique exceptional coefficient at $j$ gives the two complementary lengths $j,n-j$. Two such unordered pairs must be different to rule out a common proper factor degree. [InertiaSlopes](../TaylorGalois/InertiaSlopes.lean) and the tame inertia argument give the cycle structure needed for the stronger group conclusion.

The [orbital argument](../TaylorGalois/SekiOrbit.lean) replaces the permutation-group classification step. For each proper factorization $n=mr$, the prime selection gives a length $j$ divisible by neither $m$ nor $r$. The block argument gives primitivity. If ordered pairs of distinct points have more than one orbit, choose a proper directed orbital graph. The cycles cut its vertices into two sets. The sum $d$ of their cross-valencies satisfies $0<d<n$ and $n\mid jd$. Take the gcd $m$ of $n$ and all cut sizes with that value of $d$. Then $1<m<n$. Orthogonality for cuts with different cross-valency sums gives $n\mid mj'$ for every other cut size $j'$. This contradicts the chosen prime for $m,n/m$.

The resulting double transitivity combines with [a commutator estimate](../TaylorGalois/Commutator.lean). For $n\ge40$, a nonidentity element supported on at most a quarter of the points suffices. The prime estimates supply a complementary pair with a short cycle and a power that removes the other cycle. In odd degree, an element with two cycles is odd. See [InertiaMain](../TaylorGalois/InertiaMain.lean) for the assembled group theorem.

### Counting exceptions

For an even exceptional degree $m$, choose a signed squarefree integer $\delta$ representing a rational square class that becomes trivial over $F$. The twist of the discriminant is a rational square. There are at most $[F:\mathbb Q]$ choices of twist. Write

$$
\delta(-1)^{m/2} a(a+bm)=d t^2
$$

with signed squarefree $d$. For an odd witness index the [local computation](../TaylorGalois/EdgeClassLocal.lean) implies $\chi_d(p)=1$ at every selected prime outside the finite set dividing $\delta$. The prime set $P$ is common to all degrees $n\le m\le n+\lfloor n/200\rfloor$. Its cardinality is at least $n/(2048(1+\lfloor\log_2 n\rfloor))$ for large $n$.

The [triple-product argument](../TaylorGalois/SieveAmplify.lean) uses only multiplicativity and a complete period of a quadratic character. Let $D$ be the set of possible $d$ for a fixed twist, with $|d|\le R=O(n)$, and take $H=O(n)$ larger than every prime in $P$. There are at least $|P|^3/6$ distinct products of three primes in $P$, allowing repetitions. The sum of the characters over $D$ equals $|D|$ at each product. On expanding its second moment over integers below $H^3$, the diagonal costs at most $H^3$ per parameter. For distinct parameters the [period bound](../TaylorGalois/CountFieldCorr.lean) is at most $4R^2$, including opposite signs. The formal argument uses the weaker $16R^2$ and obtains

$$
|P|^3 |D|^2 \le 6 |D| (H^3 + 16R^2 |D|).
$$

Eventually $|P|^3\ge192R^2$, giving $|D|\ll(1+\log n)^3$. This is the original cubic estimate, retained for compatibility.

The December proof keeps the factor $|d|^{-1/2}$ in the number of degrees represented by a class. [SieveWeightedMoment](../TaylorGalois/SieveWeightedMoment.lean) inserts a squared divisor weight into the second moment. Its harmonic mass at primes gives an extra logarithmic factor in the comparison, which [SieveSmall](../TaylorGalois/SieveSmall.lean) uses to bound the number of classes with $|d|\le(1+\log_2 n)^6$ by a constant. For larger classes, the cubic count and the weight $|d|^{-1/2}$ cancel the logarithmic powers. [WeightedClassBound](../TaylorGalois/WeightedClassBound.lean) proves the resulting bounded weighted sum, including the $19/20$ success condition.

[The sharp local count](../TaylorGalois/SieveSharpLocal.lean) and [globalization](../TaylorGalois/CountFieldSieveGlobal.lean) now yield $O(\sqrt X)$. [`Reciprocal.theorem_B_sharp`](../TaylorGalois/SieveSharpMain.lean) assembles classification, the integer and real sharp counts, and limiting frequencies. Its constants are quantified before the entire multiplier array. No Brun–Titchmarsh or Siegel–Walfisz estimate is assumed in this formal proof of the sharp count.

### The numerical allowance for failed witness primes

The manuscript also permits at most $\kappa n/(100\varphi(Q)\log n)$
coefficient failures among primes in its progression inside
$(6\kappa n,7\kappa n]$, where
$\kappa=b/(8c)$ and $c$ is the manuscript's scale. The unconditional
eventual conclusion is proved in [SliceMain](../TaylorGalois/SliceMain.lean).
[NumericalLossTheta](../TaylorGalois/NumericalLossTheta.lean) now proves the
complete deduction at the original $Q/5$ threshold from two explicitly
stated theta estimates at the endpoints of this wider interval.

The [coefficient-two interval sieve](../TaylorGalois/SharpBrunTitchmarsh/Interval.lean)
is proved for interval-length/modulus ratio at least 15,000, and the
threshold guarantees this ratio in every application. The proof supplies
all upper losses, converts the two actual prime sums into a packet count
greater than four fifths of the main term, and constructs the short-cycle
and block witnesses for the actual reciprocal row. The short-cycle test
uses the same packet lower bound and the proved bottom-eighth upper bound;
it needs no second distribution estimate.

The remaining analytic input is the explicit BMOR progression theta
estimate. Its piecewise applicability domain is proved, but the estimate
itself is still an argument of the final implication. Thus the original
numerical prime-loss onset remains conditional. The
[deduction guide](NUMERICAL_LOSS_THETA.md) records the exact hypotheses;
the five main theorems described in this guide remain unconditional.

### Half-integral sections

The [uniform half-integral proposition](../TaylorGalois/InertiaHalfUniform.lean) uses $p$-adic units for all primes $p>n$ and only requires $n\ge R_F$. Irreducibility holds in all these degrees. The alternating containment statement excludes degree six. For the unweighted row, [a separate argument](../TaylorGalois/InertiaHalf.lean) covers that case as well.

The proof treats three small degrees without appealing to a classification of primitive groups. In [degree ten](../TaylorGalois/InertiaHalfShort.lean) it uses the types $(9,1)$ and $(6,4)$. In [degree twelve](../TaylorGalois/InertiaTwelveFinish.lean) the types $(11,1)$, $(9,3)$ and $(6,6)$ yield a Sylow argument and a constraint on the intersections of supports. In [degree twenty-four](../TaylorGalois/InertiaHalfTwentyFour.lean) the argument uses Sylow seven-subgroups and a seven-cycle on a set of ten letters.

## C. Binomial sections

Writing $b_n$ for the leading coefficient, the differential equation and evaluation at $1$ give

$$
\operatorname{disc}(B_{s,n})=(-1)^{n(n-1)/2}s(n+s)^{n-1}b_n^{n-2}.
$$

The leading-coefficient factor matters for nonmonic polynomials. The [formal discriminant formula](../TaylorGalois/BinomialDiscriminant.lean) uses $n\ge 2$. At degree one the discriminant equals one. The Galois classification above the threshold turns the square test into an exact test for the group.

For large $n$, the test reduces to the signed square class of $(-1)^{n/2}a(a+bn)$ in even degree. [CountFieldFormula](../TaylorGalois/CountFieldFormula.lean) reindexes it by the signed squarefree representatives of the kernel of the square-class map from $\mathbb Q$ to $F$. For each pair $(\delta,r)$ with $r=0,2$ and $\delta(-1)^{r/2}a>0$, let $d$ be the positive squarefree part of $|\delta a|$. The congruence $dv^2\equiv a+br\bmod 4b$ has $h$ solutions in one period. That pair contributes $h/(4\sqrt{bd})$ to the leading constant. The discrepancy per period is bounded independently of $X$.

[CountFieldCompute](../TaylorGalois/CountFieldCompute.lean) provides a rational approximation given the field classes. It computes the squarefree parts, counts congruence solutions and rounds integer square roots down. At precision $N$ the error lies in $[0,1/(N+1)]$. [InertiaCorollaries](../TaylorGalois/InertiaCorollaries.lean) identifies when alternating groups occur in unbounded degree, including the explicit rational case.

### Field data and zero detection

The [combined statement](../TaylorGalois/BinomialMain.lean) includes the algorithm and all the arithmetic conclusions for the same parameter and field. The [enumeration](../TaylorGalois/CountFieldEnumerate.lean) starts with a multiplication table of an integral basis $e_1,\ldots,e_d$. The entry $m_{ikj}$ is the coefficient of $e_k$ in $e_i e_j$. The trace matrix $T$ has entries $\mathrm{tr}(m_i m_j)$. If $D$ is a signed squarefree integer with a square root in $F$, the root is integral and $|D|$ divides $|\det T|$. The [divisibility proof](../TaylorGalois/CountFieldEnumerateDiscr.lean) uses nilpotence modulo each prime divisor of $D$ and the trace pairing. This includes the prime two.

For each candidate $D$, the [coordinate bound](../TaylorGalois/CountFieldEnumerateBound.lean) uses the adjugate of $T$ and absolute column sums of the multiplication matrices. The program tests the bounded integer vectors $u$ by the equation $(\sum_i u_i m_i)^2=D I$. The theorem `enumerate_eq` proves that this gives precisely the required classes. The table must be that of an integral basis. The project does not include an integral-basis algorithm from a defining polynomial.

The [exact zero test](../TaylorGalois/CountFieldDecision.lean) checks whether all congruence counts are zero. Positivity of the denominators makes this equivalent to eventual symmetry. The same module decides the group branch for an individual degree in the proven range of either C or D.

The [generating function proof](../TaylorGalois/BinomialSeries.lean) shows that the normalized series $f$ is characterized by

$
f(0)=1,\qquad f^b(1-X)^{\max(a,0)}=(1-X)^{\max(-a,0)}.
$

For two possible solutions the difference of their $b$th powers factors as their difference times a series with constant coefficient $b$. Uniqueness follows in characteristic zero. The truncations are exactly the polynomials used in the classification.

## D. Central-binomial sections

### The finite range

The finite range uses a prime-cycle argument. For $n\ge2$ and every prime $n<p\le2n+1$, put $j=(p-1)/2$. [CentralOrder](../TaylorGalois/CentralOrder.lean) proves that $j$ divides the order of the splitting-field group. The proof has four steps.

1. The affine binomial identity places all roots of the half-integral reciprocal row in the splitting field of $C_n$. Its constant coefficient has valuation zero and the coefficient at index $j$ has valuation $-1$.
2. Extend the valuation to an integer-valued order $v$ on the splitting field, with $v(p)=e$. [Newton](../TaylorGalois/Newton.lean) supplies a root $x$ of positive order. At such a root, terms of index $0$ and $j$ must tie for the minimum, so $jv(x)=e$.
3. Thus $j$ divides $e$, which divides the group order by the fundamental identity for primes in a Galois extension. When $j$ is prime and $n/2<j\le n-3$, Cauchy's theorem produces a single $j$-cycle. Transitivity and its length force primitivity, so Jordan applies.
4. The discriminant now decides equality with $A_n$ or $S_n$. [PrimeWindows](../TaylorGalois/PrimeWindows.lean) checks overlapping intervals for $26\le n\le10^7$, as well as $8,9$ and $14$ through $21$. The upper cutoff is a chosen bound for the certificate. It has no asymptotic significance.

For $11\le n\le13$ take $(p,c)=(7,3)$, and for $22\le n\le25$ take $(13,6)$. In $C_n(X+c)$ the constant coefficient has valuation one, all coefficients below index $p$ are divisible by $p$, and the coefficient of index $p$ is a unit. After division by $p$ the same tie argument works since the higher coefficients have valuation at least $-1$. [ShiftedCertificate](../TaylorGalois/ShiftedCertificate.lean) checks the integers by kernel reduction. [ShiftedGroups](../TaylorGalois/ShiftedGroups.lean) applies the resulting lower bound to the original splitting field.

In degree seven, 5 and 7 divide the order by the prime at 11 and transitivity, respectively. Intersect the group with the alternating group. Both cycles are even. The 7-cycle forces primitivity and the 5-cycle yields threefold transitivity by Marggraff. Thus a pointwise triple stabilizer has index 210. An involution in the even subgroup fixes three points, so that stabilizer has order at least two. The index in the alternating group is at most six, forcing equality by simplicity. See [Seven](../TaylorGalois/Seven.lean) and [CentralSeven](../TaylorGalois/CentralSeven.lean).

**The last two degrees.** [Arithmetic Frobenius](../TaylorGalois/ArithFrob.lean) gives an automorphism acting by $x\mapsto x^p$ after reduction. The reciprocals of the roots are integral. Their [product formula](../TaylorGalois/FrobProduct.lean) and separability of the reduction ensure that distinct roots remain distinct. For the reduced monic reversal $R$ and its induced permutation $\tau$, [FrobBridge](../TaylorGalois/FrobBridge.lean) proves

$$
\tau^m=1\quad\Longleftrightarrow\quad R\mid X^{p^m}-X .
$$

A common factor of degree $d$ gives at least $d$ fixed points of $\tau^m$.

* In [degree six modulo 5](../TaylorGalois/FrobSix.lean), a quartic factor divides $X^{125}-X$ but the whole polynomial does not. Thus $\tau^3$ is a transposition. The prime 11 gives a 5-cycle, so the transitive group is primitive and hence symmetric.
* In [degree ten modulo 29](../TaylorGalois/FrobTen.lean), the reversal divides $X^{29^{14}}-X$ and fails to divide $X^{29^2}-X$. The square of Frobenius has order seven. Jordan gives alternating containment and the sign is nontrivial. This avoids the classification of primitive groups with a 9-cycle.

### All degrees and number fields

[InertiaAll](../TaylorGalois/InertiaAll.lean) combines the finite certificates with a uniform argument starting at $10^7$. The two ranges overlap. For $n\ge5$, the [normal closure](../TaylorGalois/NormalPlaces.lean) remains unramified at every rational prime $p>n$ whenever $F$ does. Irreducibility over this normal closure gives a transitive normal subgroup of the rational permutation group. The group argument in [CentralTransfer](../TaylorGalois/CentralTransfer.lean) therefore retains alternating containment, with no bound involving the field degree. The remaining sign is determined over $F$ itself. Small degrees use direct arguments.

### Primes of irreducible reduction

**All primes in the exceptional degrees.** Suppose $n=2s(s+1)$ with $s\ge1$. If the monic reversal were irreducible modulo some prime, it would be separable there. [Finite-field conjugacy](../TaylorGalois/FrobCycle.lean) would give a single Frobenius orbit on its roots. This orbit lifts to a single cycle in the rational group via the integral root labeling. Its length is even, whereas [the sign theorem](../TaylorGalois/CentralSign.lean) makes every element even. [CentralReduction](../TaylorGalois/CentralReduction.lean) proves this contradiction for every prime, including 2. It also proves rational irreducibility of the reversal in every positive degree. This argument uses no upper cutoff.

In the other degrees a full cycle has proportion $(n-1)!/n!=1/n$ in the symmetric group. The proof of [MarksNatural](../TaylorGalois/MarksNatural.lean) establishes the needed density. Here are the main steps.

1. The full-cycle indicator is constant when the cyclic subgroup generated by a permutation is replaced by a conjugate. [Mark inversion](../TaylorGalois/Marks.lean) expresses the indicator as a rational linear combination of fixed-coset counts. The sum of the coefficients is the average of the indicator.
2. For all sufficiently large primes, [MarksField](../TaylorGalois/MarksField.lean) identifies the fixed cosets of Frobenius on $G/H$ with primes of norm $p$ in the fixed field of $H$. The argument permits a nonnormal fixed field.
3. [MarksDirichlet](../TaylorGalois/MarksDirichlet.lean) first proves the Dirichlet density and unboundedness using the real pole of the Dedekind zeta function. This suffices for the existence criterion.
4. The passage to natural density needs more than a real pole. The [radial parametrization](../TaylorGalois/TubeChart.lean) maps the boundary of a cube onto a set containing the absolute values of boundary points of the truncated fundamental cone. In dimension $d$ the image of each face requires $O(\eta^{1-d})$ balls of radius $O(\eta)$. [Polar integration](../TaylorGalois/TubeCone.lean) transfers this to an $O(\eta)$ volume bound for the boundary neighbourhood in mixed space. Lattice tiles meeting the boundary now give a [power saving in the ideal count](../TaylorGalois/PrimeSupplyTransfer.lean).
5. [Mellin continuation](../TaylorGalois/PrimeSupplyAnalytic.lean) extends the regularized zeta function across the line $\Re s=1$. The [logarithmic derivative](../TaylorGalois/PrimeZetaDeriv.lean) has the required prime-power expansion. The trigonometric inequality with coefficients $3,4,1$ excludes zeros elsewhere on the line. [Wiener–Ikehara](../TaylorGalois/TauberianWienerIkehara.lean) and [the removal of higher powers](../TaylorGalois/TauberianPrimeIdeal.lean) give a weighted prime ideal theorem.
6. [Partial summation](../TaylorGalois/MarksUnweight.lean) removes the logarithmic weights. Comparing with the rational prime count and applying the mark expansion gives the usual relative natural density. The reduction argument uses the monic reciprocal and removes the finite set of primes where separability fails.

This proof covers unions of rational conjugacy classes, which include the full-cycle class used here. The more general conditional reduction in [CatFrobCentral](../TaylorGalois/CatFrobCentral.lean) remains available as a separate lemma.

## E. Catalan sections

The argument works with the monic reciprocal $Q_n$ and transfers the result back to $P_n$ by inversion of roots. [Seki](../TaylorGalois/Seki.lean) proves irreducibility in every positive degree. It uses two Frobenius congruences, archimedean estimates for factors, and the prime product bound

$$
\prod_{n+1<p\le 2n}p>2^{n+1}\qquad(n\ge21).
$$

For degree at least $10^7$, a possible proper block $B$ of size $m$ has root sum $S_B$. [CatTraceProduct](../TaylorGalois/CatTraceProduct.lean) uses the product over distinct translates of $B$ of

$$
S_B\bigl(S_B-2m+(2n+1)\bigr).
$$

The product is a nonzero rational integer. The local trace calculation makes every prime in the window divide it. The complex bound contradicts the prime product inequality when $m\ge10\lfloor\log_2 n\rfloor$. For smaller block sizes, [CatalanAll](../TaylorGalois/CatalanAll.lean) chooses an inertia cycle whose length is larger than $m$ and indivisible by $m$.

In the finite range the proofs use modular factorization tests and prime packets. [CatFrobField](../TaylorGalois/CatFrobField.lean) deals with the sign after extension of scalars, using a large unramified prime or a direct discriminant test. [CatFrobMain](../TaylorGalois/CatFrobMain.lean) gives the group of the original polynomial and the frequency limit.

### Independent arithmetic checks

The [independent arithmetic verifier](check_tables.py) uses the gcd with the derivative for squarefreeness. For squarefree $f$ the degree of $\gcd(f,X^{p^d}-X)$ is the sum of the degrees of factors whose degrees divide $d$. Subtraction over proper divisors recovers the complete factor pattern. The checks cover both primes in each of the 30 rows for degrees 3–32, both degree-six examples of §4, the full list of odd-inertia congruences and 25 prime packets for degrees 33–17325. The packet proof also runs in Lean. The Python script computes the following discriminants independently by fraction-free elimination.

| $n$ | Discriminant | Prime of valuation one |
| --- | ---: | ---: |
| 2 | −7 | 7 |
| 3 | −543 | 181 |
| 4 | 533489 | 4409 |
| 6 | −1318026434480736 | 181 |

The same script checks the central full-cycle witnesses in degrees $2$ through $32$ outside the exceptional set. It also repeats all 2,000 quotient checks in the mod-three approximation and all 600 checks in the mod-five certificate. The final Lean theorems do not read data from Python.
