import TaylorGalois.PrimeSupplyUpperQuarter

/-!
# Short second cycles for denominators two, three, four and six

For denominators two through four, take approximately the last
quarter of the indices. Among the prime factors below the usual cutoff
there are none in a long final interval. A corresponding multiple
would have to be exactly the denominator times that prime. This would
contradict coprimality. For denominator six, accounting for the
missing power of two suffices over the full quarter.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal
namespace Terminal

variable {a : ℤ} {b C n A m z w D : ℕ}

private theorem weight (hm : 184 ≤ m) (hw : w * (3*m) ≤ 8*A) (hA : 0 < A) :
    w^m * m ! ≤ progression A b m := by
  have hle : w^m * m ! ≤ A^m := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 8) m)
    calc
      _ = w^m * (8^m * m !) := by ac_rfl
      _ ≤ w^m * (3*m)^m := Nat.mul_le_mul_left _ (Primes.fact_refined_of_le hm)
      _ ≤ _ := by rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hw _
  apply hle.trans
  unfold progression
  rw [prod_range_succ]
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.add_pos_left hA _))
  exact (show A^m = ∏ _i ∈ range m, A by rw [prod_const,card_range]).le.trans
    (prod_le_prod' fun _ _ ↦ Nat.le_add_right _ _)

private theorem many (hb : 2 ≤ b) (hn : 2^80 ≤ n) (hn' : b^4 ≤ n)
    (hA : 0 < A) (hc : A.Coprime b) (hB : A + b*m ≤ (b+1)*n)
    (hD : 2^60 ≤ D) (hz : z.Prime) (hzb : z ∣ b) (hw : w * m ! ≤ progression A b m)
    (hbig : 2^(n/512 + 160*D/100) < w * z^(m !).factorization z) :
    3 * n.sqrt < (above (progression A b m) D).card := by
  by_contra! hcard
  let S := above (progression A b m) D
  let B := A + b*m
  have hp : ∏ p ∈ S, p ≤ B^(3*n.sqrt) := by
    calc
      _ ≤ ∏ _p ∈ S, B := by
        apply prod_le_prod'
        intro p h
        obtain ⟨-,i,hi,hp⟩ := (prime_factor_iff hA).mp (mem_filter.mp h).1
        exact (Nat.le_of_dvd (Nat.add_pos_left hA _) hp).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left b hi) A)
      _ = B^S.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.add_pos_left hA _) hcard
  have ht : B^B.sqrt * (∏ p ∈ S, p) ≤ 2^(n/512) :=
    (Nat.mul_le_mul_left _ hp).trans (by rw [← pow_add]; exact trimmed_cost hb hn hn' hB)
  apply hbig.not_ge
  refine (excess_prod_lower_of_le hA hc hz hzb hw).trans
    ((excess_prod_primorial (N := D) hA hc).trans ?_)
  rw [pow_add]
  exact Nat.mul_le_mul ht (Primes.primorial_refined hD)

theorem witness_of_many (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hA : 0 < A)
    (ha : a + (b : ℤ) * (n-m : ℕ) = A)
    (hm : 4*m+7 ≤ n)
    (hmany : 3 * n.sqrt < (above (progression A b m) D).card)
    (hgap : ∀ p i : ℕ, D < p → i ≤ m → p ∣ A+b*i → n+C < p)
    (s : Finset ℕ) (hs : s.card ≤ 3*n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n+C < p ∧ 4*(n-j)+7 ≤ n ∧ j ∉ s := by
  unfold bound at hn
  have hbn : b ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) b).trans (by omega)
  have hcast (i : ℕ) : ((A + b*i : ℕ) : ℤ) = a + b * ((n-m+i : ℕ) : ℤ) := by
    push_cast
    rw [← ha, mul_add (b : ℤ), add_assoc]
  have hB : A + b*m ≤ (b+1)*n := by
    have hcast' := hcast m
    rw [show n-m+m=n by omega, ← Int.natCast_mul] at hcast'
    rw [Nat.add_mul]
    omega
  let S := above (progression A b m) D
  have hi : ∀ p ∈ S, ∃ i ≤ m, p ∣ A+b*i :=
    fun p hp ↦ ((prime_factor_iff hA).mp (mem_filter.mp hp).1).2
  choose! f hf hdvd using hi
  have hl (p : ℕ) (hp : p ∈ S) : n+C < p :=
    hgap p (f p) (mem_filter.mp hp).2 (hf _ hp) (hdvd p hp)
  have hbound (p : ℕ) (hp : p ∈ S) : A + b*f p ≤ (n+1)*n :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hf p hp)) A).trans
      (hB.trans (Nat.mul_le_mul_right n (Nat.add_le_add_right hbn _)))
  have hinj : Set.InjOn (fun p ↦ n-m + f p) (S : Set ℕ) := by
    intro p hp q hq hpeq
    have he : f p = f q := Nat.add_left_cancel hpeq
    by_contra hne
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hqr := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have hpq := (Nat.coprime_primes hpr hqr).mpr hne
    have := hl _ hp
    have := hl _ hq
    apply no_double (Nat.add_pos_left hA _) (hbound p hp) (by omega : n < p) (by omega : n < q)
    exact hpq.mul_dvd_of_dvd_of_dvd (hdvd p hp) (by rw [he]; exact hdvd q hq)
  have hex : ∃ p ∈ S, n-m + f p ∉ s := by
    by_contra! h
    have hh : S.card ≤ s.card := card_le_card_of_injOn _ h hinj
    exact hmany.not_ge (hh.trans hs)
  obtain ⟨p,hp,hnot⟩ := hex
  have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hle := hf p hp
  have hlarge := hl _ hp
  refine ⟨p,n-m+f p,⟨hpr,by omega,?_,by omega,by omega,?_⟩,hlarge,by omega,hnot⟩
  · rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · obtain ⟨c,he⟩ := hdvd p hp
    refine ⟨(c : ℤ), ?_, ?_⟩
    · rw [Int.natCast_dvd_natCast]
      intro hdiv
      apply no_double (Nat.add_pos_left hA _) (hbound p hp) (by omega : n < p) (by omega : n < p)
      rw [he]
      exact Nat.mul_dvd_mul_left p hdiv
    · rw [← hcast, he, Int.natCast_mul, mul_comm]


private theorem witness (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hA : 0 < A) (hc : A.Coprime b)
    (ha : a + (b : ℤ) * (n-m : ℕ) = A)
    (hm : 4*m+7 ≤ n)
    (hD : 2^60 ≤ D) (hz : z.Prime) (hzb : z ∣ b) (hw : w * m ! ≤ progression A b m)
    (hbig : 2^(n/512 + 160*D/100) < w * z^(m !).factorization z)
    (hgap : ∀ p i : ℕ, D < p → i ≤ m → p ∣ A+b*i → n+C < p)
    (s : Finset ℕ) (hs : s.card ≤ 3*n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n+C < p ∧ 4*(n-j)+7 ≤ n ∧ j ∉ s := by
  have hh := hn
  unfold bound at hh
  have hB : A + b*m ≤ (b+1)*n := by
    have ha' := ha
    norm_cast at ha'
    have he : b * (n-m) + b*m = b*n := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul]
    omega
  exact witness_of_many hb hn hA ha hm (many hb (by omega) (by omega) hA hc hB hD hz hzb hw hbig)
    hgap s hs

theorem factorial_part {t : ℕ} (ht : t.Prime) :
    ((m/t) !).factorization t + m/t ≤ (m !).factorization t := by
  rw [← Nat.factorization_factorial_mul ht]
  exact Nat.factorization_le_factorization_of_dvd_right
    (Nat.factorial_dvd_factorial (Nat.mul_div_le m t)) (factorial_ne_zero _) (factorial_ne_zero _)

theorem weighted {k u v E : ℕ} (hk : k ≠ 0) (hw : 2^u ≤ w^k) (hz : 2^v ≤ z^k)
    (he : E*k < u*m + v*(m !).factorization z) :
    2^E < w^m * z^(m !).factorization z := by
  apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hk).mp
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm m k,
    Nat.mul_comm ((m !).factorization z) k, pow_mul w, pow_mul z]
  apply (Nat.pow_lt_pow_right (by decide : 1 < 2) he).trans_le
  rw [pow_add, pow_mul 2 u, pow_mul 2 v]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hw _) (Nat.pow_le_pow_left hz _)

private theorem growth_three (hn : 2^80 ≤ n) (hm : m = 24*n/100-2) :
    2^(n/512 + 160*(76*n/100)/100) < 25^m * 3^(m !).factorization 3 := by
  apply weighted (k := 2) (u := 9) (v := 3) (by decide) (by decide) (by decide)
  have := factorial_part (m := m) Nat.prime_three
  have := factorial_part (m := m/3) Nat.prime_three
  omega

private theorem growth_four (hn : 2^80 ≤ n) (hm : m = 24*n/100-2) :
    2^(n/512 + 160*(81*n/100)/100) < 32^m * 2^(m !).factorization 2 := by
  apply weighted (k := 1) (u := 5) (v := 1) (by decide) (by decide) (by decide)
  have := factorial_part (m := m) Nat.prime_two
  omega

private theorem growth_six (hn : 2^80 ≤ n) (hC : 100*C ≤ n) (hm : m = n/4-2) :
    2^(n/512 + 160*(n+C)/100) < 47^m * 2^(m !).factorization 2 := by
  apply weighted (k := 2) (u := 11) (v := 2) (by decide) (by decide) (by decide)
  have := factorial_part (m := m) Nat.prime_two
  have := factorial_part (m := m/2) Nat.prime_two
  have := factorial_part (m := m/2/2) Nat.prime_two
  have := factorial_part (m := m/2/2/2) Nat.prime_two
  have := factorial_part (m := m/2/2/2/2) Nat.prime_two
  have := factorial_part (m := m/2/2/2/2/2) Nat.prime_two
  omega

/-- A multiple of a prime in the omitted range would have to be a
multiple of b. -/
private theorem gap (hb : 2 ≤ b) (hc : A.Coprime b) (hl : (b-1)*(n+C) < A)
    (hu : A + b*m < (b+1)*(D+1)) (p i : ℕ)
    (hp : D < p) (hi : i ≤ m) (hd : p ∣ A + b*i) : n+C < p := by
  by_contra! hnp
  obtain ⟨k,hk⟩ := hd
  have hlo : (b-1) * p < p*k := by
    rw [← hk]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hnp) (hl.trans_le (Nat.le_add_right _ _))
  have hhi : p*k < (b+1) * p := by
    rw [← hk]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left b hi) A).trans_lt
      (hu.trans_le (Nat.mul_le_mul_left _ hp))
  have hkp : b-1 < k := by
    rw [Nat.mul_comm p] at hlo
    exact Nat.lt_of_mul_lt_mul_right hlo
  have hkq : k < b+1 := by
    rw [Nat.mul_comm p] at hhi
    exact Nat.lt_of_mul_lt_mul_right hhi
  rw [show k = b by omega] at hk
  have hd : b ∣ A := by
    have hdiv : b ∣ A+b*i := by rw [hk]; exact dvd_mul_left _ _
    simpa using Nat.dvd_sub hdiv (dvd_mul_right b i)
  have := hc.symm.eq_one_of_dvd hd
  omega


private theorem growth_two (hn : 2^80 ≤ n) (hm : m = n/4-2) :
    2^(n/512 + 160*(68*n/100)/100) < 15^m * 2^(m !).factorization 2 := by
  apply weighted (k := 4) (u := 15) (v := 4) (by decide) (by decide) (by decide)
  have := factorial_part (m := m) Nat.prime_two
  have := factorial_part (m := m/2) Nat.prime_two
  omega

theorem outside (h : a.natAbs.Coprime b) (hb : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 6)
    (hn : bound a b C ≤ n) (s : Finset ℕ) (hs : s.card ≤ 3*n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n+C < p ∧ 4*(n-j)+7 ≤ n ∧ j ∉ s := by
  have hh := hn
  unfold bound at hh
  have hn₀ : 2^80 ≤ n := by omega
  rcases hb with rfl|rfl|rfl|rfl
  · let m := n/4-2
    obtain ⟨A,hA,hc,ha⟩ := positive_shift h (by decide) (u := n-m) (by omega)
    have hh' := ha
    norm_cast at hh'
    apply witness (by decide) hn hA hc ha (by omega) (by omega) Nat.prime_two
      (by decide) _ (growth_two hn₀ (m := m) rfl) _ s hs
    · exact weight (by omega) (by omega) hA
    · exact gap (by decide) hc (by omega) (by omega)
  · let m := 24*n/100-2
    obtain ⟨A,hA,hc,ha⟩ := positive_shift h (by decide) (u := n-m) (by omega)
    have hh' := ha
    norm_cast at hh'
    apply witness (by decide) hn hA hc ha (by omega) (by omega) Nat.prime_three
      (by decide) _ (growth_three hn₀ (m := m) rfl) _ s hs
    · exact weight (by omega) (by omega) hA
    · exact gap (by decide) hc (by omega) (by omega)
  · let m := 24*n/100-2
    obtain ⟨A,hA,hc,ha⟩ := positive_shift h (by decide) (u := n-m) (by omega)
    have hh' := ha
    norm_cast at hh'
    apply witness (by decide) hn hA hc ha (by omega) (by omega) Nat.prime_two
      (by decide) _ (growth_four hn₀ (m := m) rfl) _ s hs
    · exact weight (by omega) (by omega) hA
    · exact gap (by decide) hc (by omega) (by omega)
  · let m := n/4-2
    obtain ⟨A,hA,hc,ha⟩ := positive_shift h (by decide) (u := n-m) (by omega)
    have hh' := ha
    norm_cast at hh'
    apply witness (by decide) hn hA hc ha (by omega) (by omega) Nat.prime_two
      (by decide) _ (growth_six hn₀ (by omega) (C := C) (m := m) rfl) _ s hs
    · exact weight (by omega) (by omega) hA
    · exact fun _ _ hp _ _ ↦ hp

end Terminal

/-- A second cycle short enough for the commutator argument, without
divisibility by the degree in the opposite direction. -/
theorem terminal_small {a : ℤ} {b n C : ℕ}
    (h : a.natAbs.Coprime b) (hb : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 6)
    (hn : bound a b C ≤ n) :
    ∃ p j : ℕ, Witness a b n p j ∧ n+C < p ∧ 4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬(n-j) ∣ n := by
  obtain ⟨s,hs,hs'⟩ := forbidden_indices n (by unfold bound at hn; omega)
  obtain ⟨p,j,hp,hl,hj,hnot⟩ := Terminal.outside h hb hn s hs
  exact ⟨p,j,hp,hl,hj,hs' j hp.le hnot⟩

end TaylorGalois.PrimeSupply


