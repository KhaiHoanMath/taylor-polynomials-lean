import TaylorGalois.Primes

/-!
# Finite prime product certificates for Catalan irreducibility

An interval [a,b] of degrees shares every prime in (b+1,2a]. For the
degrees below 32768, a single gcd with 256! detects each prime above 256.
The products use balanced recursion and are checked by the kernel.
-/

namespace TaylorGalois.Primes
open Finset

private def primeWeight (p : ℕ) : ℕ :=
  if p ≤ 256 then if p.Prime then p else 1
  else if p.gcd (256).factorial = 1 then p else 1

private theorem primeWeight_eq {p : ℕ} (hu : p ≤ 65536) :
    primeWeight p = if p.Prime then p else 1 := by
  unfold primeWeight
  split
  · rfl
  rename_i h
  have hp : p.gcd (256).factorial = 1 ↔ p.Prime := by
    constructor
    · intro hg
      apply Nat.prime_def_le_sqrt.mpr
      refine ⟨by omega, ?_⟩
      intro m hm hms hmp
      have hs : Nat.sqrt p < 257 := Nat.sqrt_lt.mpr (by omega)
      have := Nat.dvd_gcd hmp (Nat.dvd_factorial (by omega) (by omega : m ≤ 256))
      rw [hg, Nat.dvd_one] at this
      omega
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun hd ↦ h (hp.dvd_factorial.mp hd))
  simp only [hp]

private def intervalWeight : ℕ → ℕ → ℕ → ℕ
  | 0, l, r => if l < r then primeWeight r else 1
  | k+1, l, r =>
    if l+1 < r then
      intervalWeight k l ((l+r)/2) * intervalWeight k ((l+r)/2) r
    else if l < r then primeWeight r else 1

private theorem intervalWeight_eq {k l r : ℕ} (hr : r ≤ 65536) (hk : r-l ≤ 2^k) :
    intervalWeight k l r = ∏ p ∈ Ioc l r, (if p.Prime then p else 1) := by
  induction k generalizing l r with
  | zero =>
    rw [pow_zero] at hk
    rw [intervalWeight]
    split
    · rw [show r = l+1 by omega, Nat.Ioc_succ_singleton, prod_singleton,
        primeWeight_eq (by omega)]
    · rw [Ioc_eq_empty_of_le (by omega), prod_empty]
  | succ k ih =>
    rw [pow_succ] at hk
    rw [intervalWeight]
    split
    · rw [ih (by omega) (by omega), ih hr (by omega),
        prod_Ioc_consecutive _ (by omega) (by omega)]
    split
    · rw [show r = l+1 by omega, Nat.Ioc_succ_singleton, prod_singleton,
        primeWeight_eq (by omega)]
    · rw [Ioc_eq_empty_of_le (by omega), prod_empty]

private theorem window_interval {a b n : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (ha' : a < 32768) (ht : 2^(b+1) < intervalWeight 17 (b+1) (2*a)) :
    2^(n+1) < ∏ p ∈ window n, p := by
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hb))
  rw [intervalWeight_eq (by omega) (by norm_num; omega), ← prod_filter] at ht
  apply ht.trans_le
  apply prod_le_prod_of_subset_of_one_le'
  · intro p hp
    obtain ⟨hpi, hpr⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hpi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hpr⟩
  · exact fun p hp _ ↦ (mem_filter.mp hp).2.one_lt.le

/-- Keep just the eight candidate residue classes in every block of 30. -/
private def chunk (i : ℕ) : ℕ :=
  let j := 30*i
  (primeWeight (j+1) * primeWeight (j+7)) *
  (primeWeight (j+11) * primeWeight (j+13)) *
  (primeWeight (j+17) * primeWeight (j+19)) *
  (primeWeight (j+23) * primeWeight (j+29))

private theorem chunk_le (i : ℕ) :
    chunk i ≤ ∏ p ∈ Ioc (30*i) (30*(i+1)), primeWeight p := by
  let A : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  have hsub : A.image (30*i + ·) ⊆ Ioc (30*i) (30*(i+1)) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    simp only [A, mem_insert, mem_singleton] at hr
    rw [mem_Ioc]
    omega
  have hle (p : ℕ) (hp : p ∈ Ioc (30*i) (30*(i+1))) : 1 ≤ primeWeight p := by
    have hp' := (mem_Ioc.mp hp).1
    unfold primeWeight
    split_ifs <;> omega
  apply le_trans _ (prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ ↦ hle p hp))
  rw [prod_image (fun x _ y _ he ↦ Nat.add_left_cancel he)]
  simp [A, chunk, mul_assoc]

private def chunks : ℕ → ℕ → ℕ → ℕ
  | 0, l, r => if l < r then chunk l else 1
  | k+1, l, r =>
    if l+1 < r then
      chunks k l ((l+r)/2) * chunks k ((l+r)/2) r
    else if l < r then chunk l else 1

private theorem chunks_le (k l r : ℕ) :
    chunks k l r ≤ ∏ p ∈ Ioc (30*l) (30*r), primeWeight p := by
  have hbase (l r : ℕ) : (if l < r then chunk l else 1) ≤
      ∏ p ∈ Ioc (30*l) (30*r), primeWeight p := by
    split
    · apply (chunk_le l).trans
      apply prod_le_prod_of_subset_of_one_le'
      · intro j hj
        rw [mem_Ioc] at hj ⊢
        omega
      · intro j hj _
        have := (mem_Ioc.mp hj).1
        unfold primeWeight
        split_ifs <;> omega
    · rw [Ioc_eq_empty_of_le (by omega), prod_empty]
  induction k generalizing l r with
  | zero => exact hbase l r
  | succ k ih =>
    rw [chunks]
    split
    · rw [← prod_Ioc_consecutive primeWeight (show 30*l ≤ 30*((l+r)/2) by omega)
        (show 30*((l+r)/2) ≤ 30*r by omega)]
      exact Nat.mul_le_mul (ih _ _) (ih _ _)
    · exact hbase l r

private theorem window_chunks {a b n : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (ha' : a < 32768) (ht : 2^(b+1) < chunks 12 ((b+30)/30) (2*a/30)) :
    2^(n+1) < ∏ p ∈ window n, p := by
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hb))
  apply (ht.trans_le (chunks_le _ _ _)).trans_le
  rw [window, prod_filter]
  let s := Ioc (30*((b+30)/30)) (30*(2*a/30))
  have hs : s ⊆ Ioc (n+1) (2*n) := by
    intro p hp
    have := mem_Ioc.mp hp
    rw [mem_Ioc]
    omega
  have he : (∏ p ∈ s, primeWeight p) = ∏ p ∈ s, if p.Prime then p else 1 := by
    apply prod_congr rfl
    intro p hp
    have := mem_Ioc.mp hp
    exact primeWeight_eq (by omega)
  rw [he]
  apply prod_le_prod_of_subset_of_one_le' hs
  intro p hp _
  have := mem_Ioc.mp hp
  split <;> omega

/-- All degrees in a certified interval have the required product. -/
private def Covered (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n ≤ b → 2^(n+1) < ∏ p ∈ window n, p

private theorem initial (a b : ℕ) (ha : a < 32768)
    (ht : 2^(b+1) < intervalWeight 17 (b+1) (2*a)) : Covered a b :=
  fun _ h₁ h₂ ↦ window_interval h₁ h₂ ha ht

private theorem wheel (a b : ℕ) (ha : a < 32768)
    (ht : 2^(b+1) < chunks 12 ((b+30)/30) (2*a/30)) : Covered a b :=
  fun _ h₁ h₂ ↦ window_chunks h₁ h₂ ha ht

private theorem join {a b c : ℕ} (h : Covered a b) (h' : Covered (b+1) c) : Covered a c := by
  intro n ha hc
  rcases le_or_gt n b with hb | hb
  · exact h n ha hb
  · exact h' n hb hc

set_option maxHeartbeats 2000000

private theorem block21 : Covered 21 21 :=
  initial 21 21 (by decide) (by decide +kernel)

private theorem block22 : Covered 22 24 :=
  initial 22 24 (by decide) (by decide +kernel)

private theorem block25 : Covered 25 27 :=
  initial 25 27 (by decide) (by decide +kernel)

private theorem block28 : Covered 28 29 :=
  initial 28 29 (by decide) (by decide +kernel)

private theorem block30 : Covered 30 32 :=
  initial 30 32 (by decide) (by decide +kernel)

private theorem block33 : Covered 33 35 :=
  initial 33 35 (by decide) (by decide +kernel)

private theorem block36 : Covered 36 39 :=
  initial 36 39 (by decide) (by decide +kernel)

private theorem block40 : Covered 40 45 :=
  initial 40 45 (by decide) (by decide +kernel)

private theorem block46 : Covered 46 51 :=
  initial 46 51 (by decide) (by decide +kernel)

private theorem block52 : Covered 52 59 :=
  initial 52 59 (by decide) (by decide +kernel)

private theorem block60 : Covered 60 69 :=
  initial 60 69 (by decide) (by decide +kernel)

private theorem block70 : Covered 70 80 :=
  initial 70 80 (by decide) (by decide +kernel)

private theorem block81 : Covered 81 89 :=
  initial 81 89 (by decide) (by decide +kernel)

private theorem block90 : Covered 90 101 :=
  initial 90 101 (by decide) (by decide +kernel)

private theorem block102 : Covered 102 116 :=
  initial 102 116 (by decide) (by decide +kernel)

private theorem block117 : Covered 117 135 :=
  initial 117 135 (by decide) (by decide +kernel)

private theorem block136 : Covered 136 161 :=
  initial 136 161 (by decide) (by decide +kernel)

private theorem block162 : Covered 162 189 :=
  initial 162 189 (by decide) (by decide +kernel)

private theorem block190 : Covered 190 221 :=
  initial 190 221 (by decide) (by decide +kernel)

private theorem block222 : Covered 222 239 :=
  wheel 222 239 (by decide) (by decide +kernel)

private theorem block240 : Covered 240 269 :=
  wheel 240 269 (by decide) (by decide +kernel)

private theorem block270 : Covered 270 299 :=
  wheel 270 299 (by decide) (by decide +kernel)

private theorem block300 : Covered 300 329 :=
  wheel 300 329 (by decide) (by decide +kernel)

private theorem block330 : Covered 330 359 :=
  wheel 330 359 (by decide) (by decide +kernel)

private theorem block360 : Covered 360 419 :=
  wheel 360 419 (by decide) (by decide +kernel)

private theorem block420 : Covered 420 479 :=
  wheel 420 479 (by decide) (by decide +kernel)

private theorem block480 : Covered 480 539 :=
  wheel 480 539 (by decide) (by decide +kernel)

private theorem block540 : Covered 540 629 :=
  wheel 540 629 (by decide) (by decide +kernel)

private theorem block630 : Covered 630 719 :=
  wheel 630 719 (by decide) (by decide +kernel)

private theorem block720 : Covered 720 809 :=
  wheel 720 809 (by decide) (by decide +kernel)

private theorem block810 : Covered 810 959 :=
  wheel 810 959 (by decide) (by decide +kernel)

private theorem block960 : Covered 960 1109 :=
  wheel 960 1109 (by decide) (by decide +kernel)

private theorem block1110 : Covered 1110 1289 :=
  wheel 1110 1289 (by decide) (by decide +kernel)

private theorem block1290 : Covered 1290 1499 :=
  wheel 1290 1499 (by decide) (by decide +kernel)

private theorem block1500 : Covered 1500 1739 :=
  wheel 1500 1739 (by decide) (by decide +kernel)

private theorem block1740 : Covered 1740 2009 :=
  wheel 1740 2009 (by decide) (by decide +kernel)

private theorem block2010 : Covered 2010 2369 :=
  wheel 2010 2369 (by decide) (by decide +kernel)

private theorem block2370 : Covered 2370 2759 :=
  wheel 2370 2759 (by decide) (by decide +kernel)

private theorem block2760 : Covered 2760 3239 :=
  wheel 2760 3239 (by decide) (by decide +kernel)

private theorem block3240 : Covered 3240 3809 :=
  wheel 3240 3809 (by decide) (by decide +kernel)

private theorem block3810 : Covered 3810 4469 :=
  wheel 3810 4469 (by decide) (by decide +kernel)

private theorem block4470 : Covered 4470 5249 :=
  wheel 4470 5249 (by decide) (by decide +kernel)

private theorem block5250 : Covered 5250 6179 :=
  wheel 5250 6179 (by decide) (by decide +kernel)

private theorem block6180 : Covered 6180 7229 :=
  wheel 6180 7229 (by decide) (by decide +kernel)

private theorem block7230 : Covered 7230 8519 :=
  wheel 7230 8519 (by decide) (by decide +kernel)

private theorem block8520 : Covered 8520 10019 :=
  wheel 8520 10019 (by decide) (by decide +kernel)

private theorem block10020 : Covered 10020 11819 :=
  wheel 10020 11819 (by decide) (by decide +kernel)

private theorem block11820 : Covered 11820 13919 :=
  wheel 11820 13919 (by decide) (by decide +kernel)

private theorem block13920 : Covered 13920 16409 :=
  wheel 13920 16409 (by decide) (by decide +kernel)

private theorem block16410 : Covered 16410 19379 :=
  wheel 16410 19379 (by decide) (by decide +kernel)

private theorem block19380 : Covered 19380 22829 :=
  wheel 19380 22829 (by decide) (by decide +kernel)

private theorem block22830 : Covered 22830 26909 :=
  wheel 22830 26909 (by decide) (by decide +kernel)

private theorem block26910 : Covered 26910 31739 :=
  wheel 26910 31739 (by decide) (by decide +kernel)

private theorem block31740 : Covered 31740 32767 :=
  wheel 31740 32767 (by decide) (by decide +kernel)

theorem two_pow_lt_window_small {n : ℕ} (hn : 21 ≤ n) (hu : n < 32768) :
    2^(n+1) < ∏ p ∈ window n, p := by
  exact (join
    (join
      (join
        (join
          (join block21 (join block22 block25))
          (join block28 (join block30 block33)))
        (join
          (join block36 (join block40 block46))
          (join (join block52 block60) (join block70 block81))))
      (join
        (join
          (join block90 (join block102 block117))
          (join (join block136 block162) (join block190 block222)))
        (join
          (join block240 (join block270 block300))
          (join (join block330 block360) (join block420 block480)))))
    (join
      (join
        (join
          (join block540 (join block630 block720))
          (join block810 (join block960 block1110)))
        (join
          (join block1290 (join block1500 block1740))
          (join (join block2010 block2370) (join block2760 block3240))))
      (join
        (join
          (join block3810 (join block4470 block5250))
          (join (join block6180 block7230) (join block8520 block10020)))
        (join
          (join block11820 (join block13920 block16410))
          (join (join block19380 block22830) (join block26910 block31740)))))) n hn (by omega)

end TaylorGalois.Primes

