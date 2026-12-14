# Canonical period and recurrent-state criteria

This continuation closes the two formulation gaps left in
[AUTOMATIC.md](AUTOMATIC.md): the specified period
`lcm(1,...,s)` for `s` states, and the graph characterization of endpoint
frequencies. The earlier total exact convergence and endpoint decision
procedures remain available.

## Closed statements

For a finite state type `σ`, the definition

```
Automatic.canonicalPeriod σ = (Finset.Icc 1 (Fintype.card σ)).lcm id
```

is exactly the least common multiple of the integers from one to the state
count. For an empty state type it is one. An actual digit system is
nonempty because it has an initial state `read 0`.

[AutomaticCanonicalPeriod](../TaylorGalois/AutomaticCanonicalPeriod.lean)
proves the following statements.

| Declaration | Conclusion |
| --- | --- |
| `Automatic.exists_canonical_power_limit` | For every finite real stochastic matrix `P`, the powers of `P ^ canonicalPeriod σ` converge. |
| `Automatic.exists_rational_canonical_power_limit` | If `P` is rational, the limiting matrix is rational. |
| `Frequency.DigitSystem.exists_canonical_rational_limit` | The digit transition powers at indices `canonicalPeriod σ * n` converge to a constructed rational matrix. |
| `Frequency.DigitSystem.automatic_frequency_criterion_canonical` | The output mean converges to `t` exactly when every entry of the limiting output column equals `t`; convergence is equivalent to constancy of that rational column. |
| `Frequency.DigitSystem.manuscript_automatic` | One statement combines the canonical-period matrix limit, the full convergence criterion, and both graph endpoint equivalences. |

The digit-system hypotheses remain the manuscript's finite reachable
system in base `q>1`, with its initial zero-loop and outputs in `[0,1]`.
The full limiting-column statement allows any rational outputs in that
interval. It therefore also covers indicator outputs.

In [AutomaticDigitGraph](../TaylorGalois/AutomaticDigitGraph.lean),
`DigitEdge i j` means that some allowed digit sends state `i` to state `j`.
`GraphRecurrent i` means that every state reachable by a directed path from
`i` has a directed path back to `i`. These are precisely the states in
closed communicating classes, expressed entirely in the digit graph.

The closed endpoint theorems are

```
mean_zero_iff_graph_recurrent
mean_one_iff_graph_recurrent
```

They characterize frequency zero by output zero at every graph-recurrent
state, and frequency one by output one at every graph-recurrent state.
No irreducibility, aperiodicity, stationary distribution or limiting
matrix is assumed.

## Proof structure

### Recurrent and transient states

[AutomaticRecurrent](../TaylorGalois/AutomaticRecurrent.lean) identifies
positive-power matrix reachability with the reflexive transitive closure
of the positive-entry graph. A reachable set of minimal cardinality gives
a recurrent state reachable from each initial state.

The indicator of the transient states is superharmonic. Each state has a
positive-probability path into a recurrent class. Taking a common finite
time and a finite maximum yields a contraction factor strictly below one
for transient mass. All these ingredients are constructed in the proof.

[AutomaticRecurrentEndpoint](../TaylorGalois/AutomaticRecurrentEndpoint.lean)
uses that contraction to prove that a nonnegative output vanishing on
recurrent states is a coboundary. Conversely, a minimum principle on a
closed communicating class shows that every nonnegative coboundary
vanishes there. The existing coboundary endpoint theorem supplies the
full-sequence limit.

### Short paths and the canonical power

[AutomaticShortPaths](../TaylorGalois/AutomaticShortPaths.lean) constructs
the sets reachable in at most `n` steps. Until such a set is closed, its
cardinality strictly increases. This proves that every reachable pair has
a path of length less than the state count.

Every state on a positive cycle consequently has a return of length
between one and the state count. That length divides the canonical
least common multiple. Hence every recurrent state of the canonical
matrix power has a positive diagonal entry.

### Eliminating residual periodicity

[AutomaticAperiodicLimit](../TaylorGalois/AutomaticAperiodicLimit.lean)
proves a square-variance identity for a stochastic average. For a vector
of finite period, sum the coordinate squares over one period. The sum of
the variance defects is a nonnegative coboundary and therefore vanishes
on recurrent states. A positive diagonal entry then forces the original
vector to be fixed at each such state. Transient decay extends fixedness
to all states.

Apply this result to the columns of the limiting projection already
constructed on some periodic power subsequence. The columns are fixed by
the original matrix. Sup-norm contraction makes the errors monotone, so
convergence on the subsequence implies convergence of the full power
sequence. Applying this to the canonical power gives the exact period
claimed in the manuscript; rationality follows from the existing
rational-power-limit theorem.

## Computational scope

These results close the mathematical identifications of the prior exact
decision procedures. [AutomaticCanonicalCertificate](../TaylorGalois/AutomaticCanonicalCertificate.lean)
also proves that every accepted projection certificate from the existing
search gives exactly the canonical-period limiting matrix. Its
`ProjectionCertificate.canonical` theorem uses uniqueness on a common
multiple of the two periods. `ProjectionCertificate.matrix_unique`
shows that different accepted certificates cannot return different
rational projection matrices.

These results do not assert a new complexity bound for the
certificate enumeration, nor do they change the digit-system input
requirements. In particular, the raw transition-table procedure continues
to rely on its correctness theorem's reachability and initial zero-loop
assumptions.

The seven added modules use the ordinary Lean kernel. They contain no
admitted proof, additional axiom, or `native_decide` proof step.
