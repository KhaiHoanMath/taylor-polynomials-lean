# Automatic frequencies: proved scope and algorithm

The automatic-sequence development now supplies the limiting matrix that
`Frequency.DigitSystem.matrix_limit_criterion` previously took as
an input. The results apply to every finite reachable digit system in base
`q > 1`, with the initial zero-loop encoded by the existing `read`/`append`
interface. The existing digit-system interface bounds outputs in `[0, 1]`.
Rational values throughout that interval are allowed in the full decision
procedure; indicator outputs are a special case.

## Main statements

* `Automatic.exists_periodic_power_limit`: every finite real row-stochastic
  matrix has a positive integer power whose successive powers converge.
* `Automatic.exists_rational_periodic_power_limit`: for a rational matrix,
  the limiting matrix also has rational entries.
* `Automatic.exists_projection_certificate`: every rational stochastic
  matrix admits a finite exact certificate, with rational error radius
  `1/2`. No limit is supplied as a hypothesis.
* `Frequency.DigitSystem.automatic_frequency_criterion`: a constructed
  rational periodic limiting matrix decides convergence through constancy
  of its output column. Any specified rational value is characterized by
  equality of all these entries to that value.
* `Frequency.DigitSystem.frequency_limit_rational`: every existing frequency
  of a finite digit system with rational output is rational.
* `Automatic.frequencyResult`: a total executable procedure on a finite
  transition table, rational output vector, and initial state. It returns
  `some r` exactly when the frequency exists and equals the rational number
  `r`; it returns `none` exactly when the frequency does not exist. The
  correctness theorems require the table's reachable digit-system
  interpretation. The raw procedure does not check reachability or the
  initial zero-loop; those properties belong to its correctness theorem's
  input specification.

## Proof of the finite stochastic theorem

The proof avoids any assumption of irreducibility, aperiodicity, a single
recurrent class, or a previously constructed stationary distribution.

1. There are finitely many Boolean support matrices. Repetition of the
   supports of powers gives a positive power with idempotent support, hence
   transitive positive support (`AutomaticSupportPower`).
2. For a stochastic matrix `M` with transitive positive support, its action
   strictly decreases the sup norm of every nonzero vector in the image of
   `1 - M` (`AutomaticTransitive`). Equality in a row average would force the
   coboundary to equal a positive maximum on a closed support set; a point
   minimizing its potential on that set gives a contradiction.
3. Compactness of the unit sphere in this finite-dimensional image gives a
   uniform contraction factor below one. Successive differences of matrix
   powers consequently have summable geometric bounds, so the powers
   converge (`AutomaticTransitiveLimit`).
4. Whenever the powers of a rational matrix converge, their limiting matrix
   has rational entries, whether the matrix is stochastic or not
   (`AutomaticPowerRational`). The limit is fixed and
   idempotent, and its complement lies in the image of `1 - M`. A rational
   linear retraction preserves these equations; uniqueness identifies the
   resulting rational matrix with the real limit.
5. For a sufficiently large power, the absolute sum of every row of the
   difference from the projection is at most `1/2`. This gives the finite
   rational certificate used by the algorithm (`AutomaticPeriodicLimit`).

The exact certificate consists of `d > 0`, a rational matrix `L`, and

```
P^d * L = L,     L * P^d = L,     L * L = L,
sum_j abs ((P^d - L) i j) <= 1/2    for every row i.
```

It implies the error bound
`abs ((P^(d*n)) i j - L i j) <= (1/2)^n` for every `n > 0`.
The verifier uses exact rational arithmetic.

## Computability and efficiency

`findProjection` first checks whether the input matrix itself is an
idempotent projection. Otherwise it enumerates natural-number encodings of
pairs consisting of a positive period and a rational matrix, and checks the finite certificate.
The existence theorem proves termination. The subsequent comparison of
the rational output-column entries is a finite equality test.

This establishes a total exact algorithm. No polynomial-time bound or
practical runtime guarantee is claimed for the enumeration. The endpoint
procedure in `AutomaticEndpointDecision` separately decides zero and one
through rational linear systems. It also uses a proved-terminating
certificate enumeration, without a complexity guarantee. Both endpoint
answers can be false when the mean converges to an interior value; use
`frequencyResult` for the general convergence decision.

## The manuscript's canonical period and graph criterion

The period is now exactly `canonicalPeriod σ = lcm(1, ..., s)`, where
`s = Fintype.card σ`. `AutomaticCanonicalPeriod` constructs the rational
limit of `P^(canonicalPeriod σ * n)` and proves the manuscript's frequency
criterion with that matrix. The period is positive even for an empty state
type; a reachable digit system itself has an initial state.

`AutomaticShortPaths` proves that every recurrent state has a positive
return path of length at most `s`. Its length divides the canonical period,
so `P^canonicalPeriod σ` has a positive diagonal on every recurrent state.
`AutomaticAperiodicLimit` combines this with the decay of the transient
part and a finite-dimensional contraction argument to prove convergence.
No strong-connectivity or single-recurrent-class assumption is added.

`Frequency.DigitSystem.manuscript_automatic` packages this limit and the
exact endpoint criteria: the mean tends to zero exactly when every
recurrent state's output is zero, and it tends to one exactly when every
recurrent state's output is one. Recurrence is defined directly through
the finite digit-transition graph and proved equivalent to the positive
matrix-power reachability relation.

The executable search may find a smaller or otherwise convenient positive
period. `Automatic.ProjectionCertificate.canonical` proves that its matrix
is nevertheless exactly the canonical-period limit. The proof compares the
two convergent subsequences on their common-multiple subsequence;
`ProjectionCertificate.matrix_unique` also proves that two accepted
certificates cannot disagree. Thus the existing executable procedure and
the manuscript's specified matrix are now formally identified.

See [AUTOMATIC_COMPLETION.md](AUTOMATIC_COMPLETION.md) for the module-level
proof map.

## Examples

`AutomaticExamples` checks certificates for a positive averaging matrix,
a two-cycle, a chain with a transient state, and a chain with two recurrent
classes. It also rejects an incorrect certificate and runs the complete
frequency procedure on a one-state system with output `1/3` and on the
binary last-digit automaton, whose frequency is `1/2`.

The mathematical statements use the ordinary Lean kernel. They contain no
`sorry`, additional axioms, or `native_decide` proof steps.
