import TaylorGalois.CountFieldFormula
import TaylorGalois.CountFieldParity

/-!
# Rational closed form of the leading coefficient

With `|a| = d t²` squarefree in `d` and `b ≥ 2`, the coefficient is either
zero or `2^(ω(b)-1) / √(b d)`. The local criterion selects between them.
-/

open Finset
open scoped Classical
noncomputable section
namespace TaylorGalois.Binomial.CountField

variable {a : ℤ} {b d t : ℕ}

private theorem coprime_factors (h : (d*t^2).Coprime b) : d.Coprime b ∧ t.Coprime b :=
  ⟨Nat.Coprime.of_dvd_left (dvd_mul_right _ _) h,
    Nat.Coprime.of_dvd_left ⟨d*t,by ring⟩ h⟩

private theorem coprime_four_mul (he : Even b) {x : ℕ} (h : x.Coprime b) :
    x.Coprime (4*b) := by
  have h2 := Nat.Coprime.of_dvd_right he.two_dvd h
  exact (h2.pow_right 2).mul_right h

theorem num_pos_rational (hd : Squarefree d) (h : (d*t^2).Coprime b) (hb : 0 < b) :
    num (4*b) d ((d:ℤ)*t^2) = 2^(b.primeFactors.card+1) := by
  obtain ⟨hd',ht⟩ := coprime_factors h
  rcases Nat.even_or_odd b with he|ho
  · have hu := num_unit (coprime_four_mul he hd') (coprime_four_mul he ht) 1
    rw [mul_one] at hu
    rw [hu,num_one_four_mul_even hb he]
  · have hc : Nat.Coprime 4 b := (Nat.coprime_two_left.mpr ho).pow_left 2
    have hu := num_unit hd' ht 1
    rw [mul_one] at hu
    rw [num_mul hc,num_four_pos hd,hu,num_one_odd ho,pow_succ']

/-- The local conditions in the negative case of the rational corollary. -/
def GoodNegative (A b : ℕ) : Prop :=
  Odd b ∧ (∀ p ∈ b.primeFactors, p%4 = 1) ∧
    (padicValNat 2 A = 0 ∨ Odd (padicValNat 2 A))

theorem num_neg_rational (hd : Squarefree d) (ht : 0 < t)
    (h : (d*t^2).Coprime b) (hb : 0 < b) :
    num (4*b) d (2*(b:ℤ)-(d:ℤ)*t^2) =
    if GoodNegative (d*t^2) b then 2^(b.primeFactors.card+1) else 0 := by
  obtain ⟨hd',ht'⟩ := coprime_factors h
  rcases Nat.even_or_odd b with he|ho
  · rw [if_neg (fun h => Nat.not_odd_iff_even.mpr he h.1)]
    have : NeZero (4*b) := ⟨by positivity⟩
    have hdo := Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right he.two_dvd hd')
    have hto := Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right he.two_dvd ht')
    have hz := num_eq_zero.mp (num_four_neg_even hdo he hto)
    apply num_eq_zero.mpr
    intro x hx
    let f := ZMod.castHom (dvd_mul_right 4 b) (ZMod 4)
    exact hz (f x) (by simpa only [map_mul,map_natCast,map_pow,map_intCast] using congrArg f hx)
  · have hc : Nat.Coprime 4 b := (Nat.coprime_two_left.mpr ho).pow_left 2
    have hu : num b d (2*(b:ℤ)-(d:ℤ)*t^2) = num b 1 (-1) := by
      rw [← num_unit hd' ht' (-1)]
      apply num_congr
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [num_mul hc,num_four_neg_odd hd ho,hu,num_neg_one_odd ho,pow_succ' 2 b.primeFactors.card]
    simp only [GoodNegative,ho,true_and,two_adic_iff hd ht]
    split_ifs <;> first | rfl | exact zero_mul _ | exact mul_zero _ | tauto

/-- Closed form over the rationals, with the sign criterion and no
group-theoretic hypotheses. -/
theorem rational_formula (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    constant ℚ a b =
      if 0 < a ∨ GoodNegative a.natAbs b then
        (2:ℝ)^(b.primeFactors.card-1) / √((b:ℝ)*part a.natAbs) else 0 := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h,show b ≠ 1 by omega] at ha
  obtain ⟨hd,t,ht,he⟩ := part_spec (Int.natAbs_pos.mpr ha0)
  let d := part a.natAbs
  have he' : a.natAbs = d*t^2 := he
  have hc : (d*t^2).Coprime b := by rw [← he']; exact ha
  let k := (signIndex a 0,d)
  have hnum :
      num (4*b) d (a+b*((2*k.1:ℕ):ℤ)) =
        if 0 < a ∨ GoodNegative a.natAbs b then 2^(b.primeFactors.card+1) else 0 := by
    have ha' := congrArg (Nat.cast : ℕ → ℤ) he'
    push_cast at ha'
    by_cases h : 0 < a
    · rw [abs_of_pos h] at ha'
      rw [if_pos (Or.inl h)]
      have hz : a+b*((2*k.1:ℕ):ℤ) = (d:ℤ)*t^2 := by simpa [k,signIndex,h] using ha'
      rw [hz]
      exact num_pos_rational hd hc (by omega)
    · rw [abs_of_neg (show a < 0 by omega)] at ha'
      have hz : a+b*((2*k.1:ℕ):ℤ) = 2*(b:ℤ)-(d:ℤ)*t^2 := by
        simp only [k,signIndex,if_neg h, Nat.sub_zero,mul_one,Nat.cast_ofNat]
        linarith
      rw [hz,num_neg_rational hd ht hc (by omega)]
      simp only [h, false_or, ← he]
  rw [leading_rat ha0,residueCount_eq,count_congruence_eq_num (by omega)]
  change (num (4*b) d (a+b*((2*k.1:ℕ):ℤ)):ℝ) / _ = _
  rw [hnum]
  split
  · have hpos : 0 < b.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hb)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_mul (by positivity),
      show b.primeFactors.card+1 = 2 + (b.primeFactors.card-1) by omega,pow_add]
    have hp : 0 < part a.natAbs := Nat.pos_of_ne_zero hd.ne_zero
    field_simp
    ring
  · rw [Nat.cast_zero,zero_div]

end TaylorGalois.Binomial.CountField
