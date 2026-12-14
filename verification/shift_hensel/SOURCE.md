# Coprime Hensel factor lifting: source and compatibility record

The theorem source is Naganori Yamaguchi's **NYLL**, revision
`62bbd45d58434d117905b0afd54fd487db8dd101`:

- Repository: <https://github.com/n-yamaguchi-0729/NYLL>
- `Nyll/ValuedFieldTheory/Valuation/Henselian/StandardEtaleLifting.lean`
- `Nyll/ValuedFieldTheory/Valuation/Henselian/EtaleLifting.lean`
- `Nyll/ValuedFieldTheory/Valuation/Henselian/CoprimeFactorLifting.lean`

The upstream source credits Naganori Yamaguchi, assisted by OpenAI Codex,
and is licensed under Apache-2.0. The exact upstream license is retained
in this directory. The source is adapted into
`TaylorGalois/FactorialShiftDiscriminantHensel.lean`; the upstream library
is not added as a dependency and its Lean or Mathlib version is not used.

The adaptation combines the three files, removes their module/public
wrappers, uses the namespace `TaylorGalois.Mittag.Hensel`, and uses the
corresponding imports in this project's pinned Mathlib. The upstream
`isLocalHom_of_le_jacobson` application is replaced by the pinned API
`isLocalHom_of_le_jacobson_bot I`. Attribution and the exact source revision
are retained in the Lean file. The resulting four theorems were checked
with this project's Lean 4.33.1 and pinned Mathlib.

`provenance.json` records the adapted source hash, exact upstream SHA-256
and Git blob hashes, license hash, and patch hash. `port.patch` changes the
concatenation of the three upstream files, in the recorded order and with
explicit boundary comments, into the adapted file. Running

```text
python3 verification/check_shift_hensel.py
```

reverses this patch in a temporary directory and verifies every upstream
file byte for byte. This provenance check is separate from the Lean build
and the transitive axiom audit.
