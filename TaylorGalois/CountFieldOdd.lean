import TaylorGalois.CountFieldPlaces
import TaylorGalois.PrimeSupplyRows

/-!
# Odd binomial sections over number fields

An interior witness prime has order one on the last coefficient and order
zero on the parameter. The discriminant identity then has odd order in the
ground number field. This argument uses only one large prime and is independent
of the alternating subgroup lower bound.
-/

namespace TaylorGalois.Binomial.CountField

open Reciprocal PrimeSupply Filter Polynomial

variable {a : ℤ} {d n p j : ℕ}

theorem val_affine (w : Witness a d n p j) {i : ℕ} (hi : i ≤ n) :
    padicValRat p ((a:ℚ) / d + i) = if i = j then 1 else 0 := by
  have : Fact p.Prime := ⟨w.prime⟩
  have hd : (d:ℚ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    intro h
    exact w.b_unit (by simp [h])
  have hdv : padicValRat p (d:ℚ) = 0 := by
    simpa using (show padicValRat p ((d:ℤ):ℚ) = 0 by
      rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd w.b_unit]; rfl)
  have h : (a:ℚ) / d + i = ((a+(d:ℤ)*i:ℤ):ℚ)/d := by
    push_cast
    field_simp
  rw [h,padicValRat.div (Int.cast_ne_zero.mpr (w.denominator_ne hi)) hd,hdv,sub_zero]
  by_cases e : i = j
  · obtain ⟨c,hc,h⟩ := w.special
    have hc' : (c:ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hc (by simp [h]))
    rw [if_pos e, e, h, Int.cast_mul, Int.cast_natCast,
      padicValRat.mul hc' (Nat.cast_ne_zero.mpr w.prime.ne_zero),
      padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hc, padicValRat.self w.prime.one_lt]
    simp
  · rw [if_neg e, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (w.not_dvd hi e)]
    rfl

theorem val_b (hd : d ≠ 0) (ha : ¬(d:ℤ) ∣ a) (w : Witness a d n p j)
    {i : ℕ} (hi : i ≤ n) :
    padicValRat p (b ((a:ℚ)/d) i) = if j < i then 1 else 0 := by
  have : Fact p.Prime := ⟨w.prime⟩
  have hs := admissible_rat ℚ hd ha
  induction i with
  | zero => simp
  | succ i ih =>
    have hp := val_affine w (Nat.le_of_succ_le hi)
    have hu : padicValRat p ((i:ℚ)+1) = 0 := by
      have h := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (lt_of_le_of_lt hi w.large)
      simpa [padicValNat.eq_zero_of_not_dvd h] using
        (padicValRat.of_nat (p := p) (n := i+1))
    have h := congrArg (padicValRat p) (b_succ ((a:ℚ)/d) i)
    rw [padicValRat.mul (b_ne_zero hs _) (by positivity), hu, add_zero,
      padicValRat.mul (hs i) (b_ne_zero hs i), hp, ih (Nat.le_of_succ_le hi)] at h
    rw [h]
    split_ifs <;> omega

theorem cast_b (F : Type*) [Field F] [CharZero F] (s : ℚ) (n : ℕ) :
    ((b s n : ℚ):F) = b (s:F) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply mul_right_cancel₀ (show (n:F)+1 ≠ 0 by exact_mod_cast (Nat.succ_pos n).ne')
    rw [b_succ]
    have h := congrArg (Rat.cast : ℚ → F) (b_succ s n)
    push_cast at h
    rw [ih] at h
    exact h

/-- An interior witness forces a nonsquare discriminant in odd degree. -/
theorem odd_nonsquare_of_witness (F : Type*) [Field F] [NumberField F]
    (hd : d ≠ 0) (ha : ¬(d:ℤ) ∣ a) (hn : 2 ≤ n) (ho : Odd n)
    (w : Witness a d n p j) (hj : j < n) (hu : UnramifiedAbove F n) :
    ¬ IsSquare (B ((a:F)/d) n).discr := by
  have : Fact p.Prime := ⟨w.prime⟩
  obtain ⟨v,hv⟩ := exists_order F w.prime (hu p w.prime w.large)
  let s := (a:ℚ)/d
  have hs : Admissible s := admissible_rat ℚ hd ha
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hsu : padicValRat p s = 0 := by
    simpa [s,w.pos.ne] using val_affine w (Nat.zero_le _)
  have hbu : padicValRat p (b s n) = 1 := (val_b hd ha w le_rfl).trans (if_pos hj)
  let D := (-1:ℚ)^(n*(n-1)/2) * s * (s+n)^(n-1) * b s n^(n-2)
  have h1 := hs n
  have h2 := b_ne_zero hs n
  have hD : D ≠ 0 := by unfold D; positivity
  have hDF : (B ((a:F)/d) n).discr = (D:F) := by
    rw [discr_B (admissible_rat F hd ha) hn]
    unfold D
    push_cast
    rw [cast_b]
    unfold s
    push_cast
    rfl
  rw [hDF]
  rintro ⟨z,hz⟩
  have hz0 : z ≠ 0 := fun h => Rat.cast_ne_zero.mpr hD (hz.trans (by rw [h,mul_zero]))
  apply_fun v.val at hz
  rw [hv D hD, v.mul hz0 hz0] at hz
  unfold D at hz
  rw [padicValRat.mul (by positivity) (pow_ne_zero _ h2),
    padicValRat.mul (by positivity) (pow_ne_zero _ h1),
    padicValRat.mul (by positivity) hs0] at hz
  simp only [padicValRat.pow, padicValRat.neg, padicValRat.one, hsu, hbu,
    mul_zero, mul_one, zero_add] at hz
  obtain ⟨r,hr⟩ := ho
  have h : ((n-1 : ℕ) : ℤ) = 2*(r:ℤ) := by omega
  rw [h,mul_assoc] at hz
  omega

theorem odd_nonsquare_of_bound (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime d) (hd : 2 ≤ d) (hn : bound a d 0 ≤ n)
    (hu : UnramifiedAbove F n) (ho : Odd n) :
    ¬ IsSquare (B ((a:F)/d) n).discr := by
  obtain ⟨p,q,j,k,w,_,_,_,hj,_⟩ := witnesses ha hd hn
  exact odd_nonsquare_of_witness F (by omega) (nonintegral ha hd)
    (by unfold bound at hn; omega) ho w hj hu

theorem eventually_odd_nonsquare (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime d) (hd : 2 ≤ d) :
    ∀ᶠ n in atTop, Odd n → ¬ IsSquare (B ((a:F)/d) n).discr := by
  filter_upwards [eventually_ge_atTop (bound a d 0), eventually_unramifiedAbove F] with n hn hu
  exact odd_nonsquare_of_bound F ha hd hn hu

end TaylorGalois.Binomial.CountField
