import TaylorGalois.FactorialShiftSquareClassFibers

/-!
# Uniform power bounds for consecutive-product square-class fibers

The exact bounds are uniform in the square-class representative. Taking
larger powers gives the exponent `1/2 + ε` in Weinbaum's multiplicity
argument. These statements concern finite sets of actual integers.
-/

namespace TaylorGalois.Mittag.SquareClassFibers
open Nat Finset
open scoped Classical

theorem squarefree_divisors_card_le (Q : ℕ) (hQ : Q ≠ 0) :
    (Q.divisors.filter (fun d => Squarefree d)).card ≤ 2^Q.primeFactors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun d => d.primeFactors)
  · intro d hd
    apply mem_powerset.mpr
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hQ
  · intro d hd e he hde
    have hd' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
    have he' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp he).2
    dsimp at hde
    rw [←hd',←he',hde]

/-- Replace the divisor count by the number of subsets of prime support. -/
theorem consecutive_square_class_count_prime_support (s h D X : ℕ)
    (hh : 0 < h) (hD : 0 < D) :
    ((Icc 0 X).filter (fun n => IsSquare (D*(n+s+1).ascFactorial h))).card ≤
      2^(D*h.factorial).primeFactors.card*(X+s+1).sqrt := by
  let T := ((D*h.factorial).divisors.filter (fun d => Squarefree d)) ×ˢ
    Icc 1 (X+s+1).sqrt
  let U := T.image (fun v : ℕ × ℕ => v.2^2*v.1)
  have hc : ((Icc 0 X).filter
      (fun n => IsSquare (D*(n+s+1).ascFactorial h))).card ≤ U.card := by
    apply card_le_card_of_injOn (fun n => n+s+1)
    · intro n hn
      obtain ⟨hn,hs⟩ := mem_filter.mp hn
      obtain ⟨d,hd,b,hb,hsf,he⟩ := exists_divisor_square_parameter (M:=X+s+1)
        (by omega : 0 < n+s+1) (by have := (mem_Icc.mp hn).2; omega) hh hD hs
      exact mem_image.mpr ⟨(d,b),mem_product.mpr ⟨mem_filter.mpr ⟨hd,hsf⟩,hb⟩,he⟩
    · intro n _ m _ he
      dsimp at he
      omega
  calc
    _ ≤ U.card := hc
    _ ≤ T.card := card_image_le
    _ = ((D*h.factorial).divisors.filter (fun d => Squarefree d)).card*
        (X+s+1).sqrt := by simp [T,Nat.card_Icc]
    _ ≤ 2^(D*h.factorial).primeFactors.card*(X+s+1).sqrt :=
      Nat.mul_le_mul_right _ (squarefree_divisors_card_le _
        (Nat.mul_pos hD (Nat.factorial_pos h)).ne')

/-- Elementary uniform subpower bound, expressed using natural powers. -/
theorem prime_support_power_bound (Q k : ℕ) (hQ : 0 < Q) :
    2^(k*Q.primeFactors.card) ≤ 2^(k*2^k)*Q := by
  let A := Q.primeFactors.filter (fun p => p < 2^k)
  let B := Q.primeFactors.filter (fun p => ¬p < 2^k)
  have hAc : A.card ≤ 2^k := by
    apply (card_le_card (t := range (2^k)) ?_).trans_eq (card_range _)
    intro p hp
    exact mem_range.mpr (mem_filter.mp hp).2
  have hcards : A.card+B.card=Q.primeFactors.card :=
    card_filter_add_card_filter_not (s:=Q.primeFactors) (fun p => p < 2^k)
  have hBdiv : (∏ p ∈ B,p) ∣ Q := by
    exact (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans Q.prod_primeFactors_dvd
  have hBp : 2^(k*B.card) ≤ Q := by
    calc
      _ = (2^k)^B.card := by rw [pow_mul]
      _ = ∏ p ∈ B,2^k := by simp
      _ ≤ ∏ p ∈ B,p := prod_le_prod' (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
      _ ≤ Q := Nat.le_of_dvd hQ hBdiv
  calc
    _ = 2^(k*A.card)*2^(k*B.card) := by rw [←pow_add,←mul_add,hcards]
    _ ≤ 2^(k*2^k)*Q := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k hAc)) hBp

/-- Uniform exact multiplicity bound for a representative within the
natural degree-`h` envelope. The parameter `k` is arbitrary. -/
theorem consecutive_square_class_count_power (s h D X k : ℕ)
    (hh : 0 < h) (hD : 0 < D) (hDX : D ≤ (X+s+h)^h) :
    (((Icc 0 X).filter (fun n => IsSquare (D*(n+s+1).ascFactorial h))).card)^(2*k) ≤
      2^((2*k)*2^(2*k))*h.factorial*(X+s+h)^(h+k) := by
  have hc := consecutive_square_class_count_prime_support s h D X hh hD
  have hprime := prime_support_power_bound (D*h.factorial) (2*k)
    (Nat.mul_pos hD (Nat.factorial_pos h))
  have hsqrt : ((X+s+1).sqrt)^(2*k) ≤ (X+s+h)^k := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have ht := Nat.sqrt_le' (X+s+1)
    omega
  calc
    _ ≤ (2^(D*h.factorial).primeFactors.card*(X+s+1).sqrt)^(2*k) :=
      Nat.pow_le_pow_left hc _
    _ = 2^((2*k)*(D*h.factorial).primeFactors.card)*((X+s+1).sqrt)^(2*k) := by
      rw [mul_pow,←pow_mul]
      congr 2
      ring
    _ ≤ (2^((2*k)*2^(2*k))*(D*h.factorial))*(X+s+h)^k :=
      Nat.mul_le_mul hprime hsqrt
    _ ≤ (2^((2*k)*2^(2*k))*((X+s+h)^h*h.factorial))*(X+s+h)^k := by
      gcongr
    _ = 2^((2*k)*2^(2*k))*h.factorial*(X+s+h)^(h+k) := by
      rw [pow_add]
      ring

/-- The exponent `3/4` already suffices in the distinct-character step. -/
theorem consecutive_square_class_count_fourth (s h D X : ℕ)
    (hh : 0 < h) (hD : 0 < D) (hDX : D ≤ (X+s+h)^h) :
    (((Icc 0 X).filter (fun n => IsSquare (D*(n+s+1).ascFactorial h))).card)^(4*h) ≤
      2^((4*h)*2^(4*h))*h.factorial*(X+s+h)^(3*h) := by
  simpa only [show 2*(2*h)=4*h by omega,show h+2*h=3*h by omega] using
    consecutive_square_class_count_power s h D X (2*h) hh hD hDX

end TaylorGalois.Mittag.SquareClassFibers
