/-
Copyright (c) 2026 Coder-Osman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coder-Osman
-/

import TaylorGalois.SylvesterSchur.FiniteCheckCore
import TaylorGalois.SylvesterSchur.FiniteCheckDataPart2

/-!
# Finite Verification for `n ≤ 2304`

This file proves the finite-range Sylvester-Schur statement:
for `n ≤ 2304`, `0 < k`, and `2 * k ≤ n`, there exists a prime `p` such that
`k < p` and `p ∣ n.choose k`.

## Strategy

For fixed `n`, let `m := n / 2`. For each prime `p`, define the interval
with endpoints `lo n p := n % p + 1` and `hi n p := min (p - 1) m`.
If `k` lies in this interval, then `n % p < k` and `k < p`; hence
`prime_dvd_choose_of_mod_lt` (the Lucas bridge) yields `p ∣ n.choose k`.

So the finite problem is reduced to covering `[1, m]` by intervals of this form.
The certificate type `RowCert` stores up to three primes, and `RowValid n c`
encodes one-, two-, or three-interval coverage via endpoint equalities and
link inequalities.

## Reflection and Soundness

`checkRow n c : Bool` validates a row certificate using small computations
(`minFac`, modular arithmetic, and bounded comparisons). The soundness lemma
`rowValid_of_cached` turns a successful check into `RowValid n c`.
The precomputed table in `FiniteCheckDataPart2` supplies such certificates
for all `2 ≤ n ≤ 2304`.

Given `RowValid n c`, `choose_prime_from_rowValid` selects a covering prime
for a given `k`, producing `p.Prime`, `n % p < k`, and `k < p`.
Applying `prime_dvd_choose_of_mod_lt` finishes the argument.

This layered approach keeps proof terms small, avoids large `decide` expansions,
and does not rely on `native_decide`.
-/

namespace SylvesterSchur
namespace FiniteCheck2304

/-- Finite verification for `n ≤ 2304` using precomputed interval certificates. -/
theorem exists_prime_gt_and_dvd_choose_small
    {n k : Nat} (hn : n ≤ 2304) (hk : 0 < k) (h2k : 2 * k ≤ n) :
    ∃ p : Nat, p.Prime ∧ k < p ∧ p ∣ n.choose k := by
  have h2 : 2 ≤ n := by omega
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk
  have hk2 : k ≤ n / 2 := by omega
  rcases cachedRowWitnessExists2304 n h2 hn with ⟨c, hc⟩
  have hCached : RowValidCached n c := by
    simpa [RowValidCached] using hc
  have hrow : RowValid n c := rowValid_of_cached hCached
  rcases choose_prime_from_rowValid (c := c) hk1 hk2 hrow with
    ⟨p, hp, _, hmod, hkp⟩
  refine ⟨p, hp, hkp, prime_dvd_choose_of_mod_lt hp hkp hmod⟩

end FiniteCheck2304
end SylvesterSchur
