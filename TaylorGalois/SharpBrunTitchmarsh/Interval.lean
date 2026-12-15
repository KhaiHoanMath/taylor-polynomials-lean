import TaylorGalois.SharpBrunTitchmarsh.NumericalDenominator

/-!
# A sharp interval bound for primes in one progression

The weighted-sieve input and its explicit denominator are adapted from the
attributed Atlas proofs in this directory. The translation to arbitrary real
endpoints below is new to this continuation. A two-unit rounding reserve in
the denominator preserves the exact coefficient two.
-/

noncomputable section
open scoped BigOperators
open MathlibExt.NumberTheory.PrimeCounting

namespace TaylorGalois.Primes.SharpBrunTitchmarsh

/-- A finite set of prime values of one linear form, with the exact
weighted-sieve coefficient and two units reserved for rounding. -/
theorem linear_prime_card_bound (N q a : ℕ) (hN : 15000 ≤ N) (hq : 0 < q)
    (T : Finset ℕ) (hT : T ⊆ Finset.range N)
    (hprime : ∀ n ∈ T, (q * n + a).Prime) :
    (T.card : ℝ) < (q : ℝ) / q.totient * ((2 * N - 4) / Real.log N) := by
  classical
  let z := Nat.sqrt (2 * N / 3)
  let Tsmall := T.filter fun n ↦ q * n + a ≤ z
  let S := T.filter fun n ↦ ¬ q * n + a ≤ z
  have hz100 : 100 ≤ z := Nat.le_sqrt'.mpr (by omega)
  have hz : 0 < z := by omega
  have hsplit : Tsmall.card + S.card = T.card := by
    simpa only [Tsmall, S] using
      Finset.card_filter_add_card_filter_not (s := T) (fun n ↦ q * n + a ≤ z)
  have hsmall : Tsmall.card ≤ Nat.primeCounting z := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun n ↦ q * n + a)
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      exact Nat.mem_primesLE.mpr ⟨hn'.2, hprime n hn'.1⟩
    · intro n hn r hr heq
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel heq)
  have hcount : (T.card : ℝ) ≤ Nat.primeCounting z + S.card := by
    exact_mod_cast (show T.card ≤ Nat.primeCounting z + S.card by omega)
  have hS : S ⊆ Finset.range N := Finset.filter_subset _ _ |>.trans hT
  have hSprime : ∀ n ∈ S, (q * n + a).Prime :=
    fun n hn ↦ hprime n (Finset.mem_filter.mp hn).1
  have hSlarge : ∀ n ∈ S, z < q * n + a :=
    fun n hn ↦ Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2
  let D : ℝ := ∑ r ∈ Finset.Icc 1 z,
    ((N : ℝ) + 3 * (r : ℝ) * z / 2)⁻¹ *
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r)
  have hsieve : D * S.card ^ 2 ≤ ((q : ℝ) / Nat.totient q) * S.card := by
    simpa only [D] using
      arithmeticLargeSieve_progression N z q a hz hq S hS hSprime hSlarge
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hDensity : (Real.log N + 13 / 50) / (2 * N) < D :=
    btSieveDensityLower N hN
  have hDpos : 0 < D := (show 0 < (Real.log N + 13 / 50) / (2 * N) by positivity).trans hDensity
  have hphi : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hScard : (S.card : ℝ) ≤ ((q : ℝ) / Nat.totient q) * D⁻¹ := by
    by_cases hSzero : S.card = 0
    · rw [hSzero]
      norm_num
      positivity
    · have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hSzero
      have hcancel : D * S.card ≤ (q : ℝ) / Nat.totient q := by
        apply le_of_mul_le_mul_right ?_ hSpos
        simpa only [pow_two, mul_assoc] using hsieve
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hDpos).2
      simpa only [mul_comm] using hcancel
  have hratioOne : (1 : ℝ) ≤ (q : ℝ) / Nat.totient q := by
    rw [one_le_div hphi]
    exact_mod_cast Nat.totient_le q
  have hden : (Nat.primeCounting z : ℝ) + D⁻¹ <
      (2 * N - 4) / Real.log N := by
    simpa only [D, z] using btLargeSieveDenominator N hN
  have hsmallScale : (Nat.primeCounting z : ℝ) ≤
      ((q : ℝ) / Nat.totient q) * Nat.primeCounting z := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hratioOne
      (show 0 ≤ (Nat.primeCounting z : ℝ) by positivity))
  calc
    (T.card : ℝ) ≤ Nat.primeCounting z + S.card := hcount
    _ ≤ ((q : ℝ) / Nat.totient q) * ((Nat.primeCounting z : ℝ) + D⁻¹) := by
      calc
        (Nat.primeCounting z : ℝ) + S.card ≤
            ((q : ℝ) / Nat.totient q) * Nat.primeCounting z +
              ((q : ℝ) / Nat.totient q) * D⁻¹ := by
          exact add_le_add hsmallScale hScard
        _ = _ := by ring
    _ < _ := mul_lt_mul_of_pos_left hden (by positivity)

/-- The coefficient-two interval Brun–Titchmarsh estimate in the large-ratio
range. It applies directly to any finite set of actual primes in the stated
real interval and residue class. -/
theorem interval_progression_bound (T : Finset ℕ) (x y : ℝ) (q a : ℕ)
    (hq : 0 < q) (hx : 0 ≤ x) (hy : 15000 ≤ y / q)
    (hprime : ∀ p ∈ T, p.Prime)
    (hlower : ∀ p ∈ T, x < p)
    (hupper : ∀ p ∈ T, (p : ℝ) ≤ x + y)
    (hmod : ∀ p ∈ T, p ≡ a [MOD q]) :
    (T.card : ℝ) < 2 * y / ((q.totient : ℝ) * Real.log (y / q)) := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : 0 ≤ y / q := by linarith
  have hyR : 0 < y := (div_pos_iff_of_pos_right hqR).mp (by linarith)
  let m := ⌊x / q⌋₊
  let N := ⌊y / q⌋₊ + 2
  let a0 := a % q
  let b := q * m + a0
  let f : ℕ → ℕ := fun p ↦ p / q - m
  let S := T.image f
  have hmf : (m : ℝ) ≤ x / q := Nat.floor_le (div_nonneg hx hqR.le)
  have hqm : (q : ℝ) * m ≤ x := by
    have := (le_div_iff₀ hqR).mp hmf
    nlinarith
  have hxm : x < ((m : ℝ) + 1) * q :=
    (div_lt_iff₀ hqR).mp (Nat.lt_floor_add_one (x / q))
  have hyn : y < ((⌊y / q⌋₊ : ℝ) + 1) * q :=
    (div_lt_iff₀ hqR).mp (Nat.lt_floor_add_one (y / q))
  have hmdiv (p : ℕ) (hp : p ∈ T) : m ≤ p / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    have hnat : q * m ≤ p := by exact_mod_cast hqm.trans (hlower p hp).le
    simpa only [mul_comm] using hnat
  have hreconstruct (p : ℕ) (hp : p ∈ T) : q * f p + b = p := by
    dsimp only [f, b, a0]
    calc
      q * (p / q - m) + (q * m + a % q) = q * ((p / q - m) + m) + a % q := by ring
      _ = q * (p / q) + a % q := by rw [Nat.sub_add_cancel (hmdiv p hp)]
      _ = p := by rw [← hmod p hp, add_comm]; exact Nat.mod_add_div p q
  have hcastN : (N : ℝ) = (⌊y / q⌋₊ : ℝ) + 2 := by simp [N]
  have hfbound (p : ℕ) (hp : p ∈ T) : f p < N := by
    have hrec : (q : ℝ) * f p + ((q : ℝ) * m + a0) = p := by
      exact_mod_cast hreconstruct p hp
    have htop := hupper p hp
    have hb0 : (0 : ℝ) ≤ a0 := by positivity
    have hless : (f p : ℝ) < (N : ℝ) := by
      rw [hcastN]
      nlinarith
    exact_mod_cast hless
  have hSinj : Set.InjOn f T := by
    intro p hp r hr heq
    rw [← hreconstruct p hp, ← hreconstruct r hr, heq]
  have hcard : S.card = T.card := Finset.card_image_of_injOn hSinj
  have hS : S ⊆ Finset.range N := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (hfbound p hp)
  have hSp : ∀ n ∈ S, (q * n + b).Prime := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    simpa only [hreconstruct p hp] using hprime p hp
  have hfloor : 15000 ≤ ⌊y / q⌋₊ := Nat.le_floor hy
  have hN : 15000 ≤ N := by dsimp [N]; omega
  have hbound := linear_prime_card_bound N q b hN hq S hS hSp
  rw [hcard] at hbound
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlogt : 0 < Real.log (y / q) := Real.log_pos (by linarith)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogle : Real.log (y / q) ≤ Real.log N := by
    apply Real.log_le_log (by linarith)
    rw [hcastN]
    linarith [Nat.lt_floor_add_one (y / q)]
  have hnumer : (q : ℝ) * (2 * N - 4) ≤ 2 * y := by
    have hfl := (le_div_iff₀ hqR).mp (Nat.floor_le ht)
    rw [hcastN]
    nlinarith only [hfl]
  have hcompare : (q : ℝ) / q.totient * ((2 * N - 4) / Real.log N) ≤
      2 * y / ((q.totient : ℝ) * Real.log (y / q)) := by
    calc
      (q : ℝ) / q.totient * ((2 * N - 4) / Real.log N) =
          (q * (2 * N - 4)) / ((q.totient : ℝ) * Real.log N) := by ring
      _ ≤ 2 * y / ((q.totient : ℝ) * Real.log N) :=
        div_le_div_of_nonneg_right hnumer (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hlogle hphi.le)
  exact hbound.trans_le hcompare

end TaylorGalois.Primes.SharpBrunTitchmarsh
