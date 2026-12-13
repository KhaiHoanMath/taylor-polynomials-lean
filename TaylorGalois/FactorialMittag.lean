import TaylorGalois.FactorialNewtonOrder
import TaylorGalois.FactorialValuation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# The two Mittag--Leffler Newton edges

The coefficients are arbitrary nonzero bounded integers. The factorial
arguments are `m*j+s`; the manuscript uses `s=0` and `s=1`. The theorem
records the actual rational coefficient valuations and the internal
edge in the shifted family, without an irreducibility assumption.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Reciprocal Tail Factorial
open scoped Classical

/-- A factorial-arithmetic-progression section. -/
def sectionPoly (m s n : ℕ) (b : ℕ → ℤ) : ℚ[X] :=
  ∑ j ∈ range (n+1), monomial j ((b j : ℚ)/((m*j+s).factorial : ℚ))

/-- The integer multiplier condition in the Mittag--Leffler proposition. -/
structure Bounded (B : ℕ) (b : ℕ → ℤ) : Prop where
  nonzero : ∀ j, b j ≠ 0
  bound : ∀ j, (b j).natAbs ≤ B
  constant : (b 0).natAbs=1

variable {m s n p B : ℕ} {b : ℕ → ℤ}

theorem sectionPoly_coeff (m s n : ℕ) (b : ℕ → ℤ) (j : ℕ) :
    (sectionPoly m s n b).coeff j =
      if j ≤ n then (b j : ℚ)/((m*j+s).factorial : ℚ) else 0 := by
  simp [sectionPoly,finsetSum_coeff,coeff_monomial,mem_range]

theorem sectionPoly_coeff_ne (hb : ∀ j, b j ≠ 0) {j : ℕ} (hj : j ≤ n) :
    (sectionPoly m s n b).coeff j ≠ 0 := by
  rw [sectionPoly_coeff,if_pos hj]
  exact div_ne_zero (Int.cast_ne_zero.mpr (hb j)) (by exact_mod_cast Nat.factorial_ne_zero _)

theorem sectionPoly_degree (hb : ∀ j, b j ≠ 0) :
    (sectionPoly m s n b).natDegree=n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (sectionPoly_coeff_ne hb le_rfl)
  exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by rw [sectionPoly_coeff,if_neg hi.not_ge])

theorem Bounded.not_dvd (hb : Bounded B b) (hBp : B < p) (j : ℕ) :
    ¬ (p : ℤ) ∣ b j := by
  intro hd
  have hd' : p ∣ (b j).natAbs := by
    exact Int.natCast_dvd.mp hd
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr (hb.nonzero j)) hd'
  have hu := hb.bound j
  omega

/-- Below the square of the prime Legendre's formula has only one term. -/
theorem factorial_valuation_below_square (hp : p.Prime) {j : ℕ} (hj : j < p^2) :
    padicValNat p j.factorial=j/p := by
  let : Fact p.Prime := ⟨hp⟩
  have hjp : j/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hj)
  rw [factorial_valuation_div,padicValNat.eq_zero_of_not_dvd
    (mt hp.dvd_factorial.mp hjp.not_ge),zero_add]

/-- Exact coefficient valuations for either family at a large prime. -/
theorem sectionPoly_coeff_val (hp : p.Prime) (hb : Bounded B b) (hBp : B < p)
    (hsq : m*n+s < p^2) {j : ℕ} (hj : j ≤ n) :
    padicValRat p ((sectionPoly m s n b).coeff j) = -((m*j+s)/p : ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [sectionPoly_coeff,if_pos hj,padicValRat.div (by exact_mod_cast hb.nonzero j)
    (by exact_mod_cast Nat.factorial_ne_zero _),padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd (hb.not_dvd hBp j),padicValRat.of_nat,
    factorial_valuation_below_square hp
      ((Nat.add_le_add_right (Nat.mul_le_mul_left m hj) s).trans_lt hsq)]
  simp

private theorem coefficient_weight (hp : p.Prime) (hb : Bounded B b) (hBp : B < p)
    (hsq : m*n+s < p^2) {j : ℕ} (hj : j ≤ n) :
    coefficientWeight (@pOrder p ⟨hp⟩) (a := p) (b := m) (sectionPoly m s n b) j =
      ((m*j+s)%p : ℕ)-(s : ℤ) := by
  unfold coefficientWeight
  change (p : ℤ)*padicValRat p ((sectionPoly m s n b).coeff j)+(m : ℤ)*j=_
  rw [sectionPoly_coeff_val hp hb hBp hsq hj]
  have hd := Nat.mod_add_div (m*j+s) p
  have hdz : ((m*j+s)%p : ℕ)+(p : ℤ)*((m*j+s)/p : ℕ)=(m : ℤ)*j+s := by
    exact_mod_cast hd
  linarith

/-- Every coefficient lies above the line of slope `-m/p`. Its two
contact points differ by exactly `p`. -/
theorem newton_edge (hp : p.Prime) (hb : Bounded B b) (hBp : B < p)
    (hm : 0 < m) (hmp : m < p) (hnp : n < 2*p) (hsq : m*n+s < p^2)
    {j₀ : ℕ} (hj₀ : j₀ < p) (hjn : j₀+p ≤ n) (hcontact : p ∣ m*j₀+s) :
    WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := m)
      (sectionPoly m s n b) j₀ (j₀+p) (-(s : ℤ)) := by
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hmp)
  have hcontact' : p ∣ m*(j₀+p)+s := by
    rw [show m*(j₀+p)+s=(m*j₀+s)+m*p by ring]
    exact dvd_add hcontact (dvd_mul_left p m)
  have hz : (m*j₀+s)%p=0 := Nat.mod_eq_zero_of_dvd hcontact
  have hz' : (m*(j₀+p)+s)%p=0 := Nat.mod_eq_zero_of_dvd hcontact'
  have hindices (j : ℕ) (hj : j ≤ n) (hmod : (m*j+s)%p=0) : j=j₀ ∨ j=j₀+p := by
    have he : Nat.ModEq p (m*j+s) (m*j₀+s) := by change _ = _; rw [hmod,hz]
    have he' := Nat.ModEq.cancel_left_of_coprime hcop (he.add_right_cancel' s)
    have hjmod : j%p=j₀ := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hj₀] using he'
    have hd := Nat.mod_add_div j p
    have hdiv : (j/p : ℕ) < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    have hcases : (j/p : ℕ)=0 ∨ (j/p : ℕ)=1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hdiv)
    rcases hcases with h | h
    · left
      rw [h,mul_zero,add_zero] at hd
      omega
    · right
      rw [h,mul_one] at hd
      omega
  refine ⟨sectionPoly_coeff_ne hb.nonzero (by omega),sectionPoly_coeff_ne hb.nonzero hjn,?_,?_,?_,?_⟩
  · rw [coefficient_weight hp hb hBp hsq (by omega),hz]
    simp
  · rw [coefficient_weight hp hb hBp hsq hjn,hz']
    simp
  · intro j hj
    have hle : j ≤ n := by
      by_contra hh
      exact hj (by rw [sectionPoly_coeff,if_neg hh])
    rw [coefficient_weight hp hb hBp hsq hle]
    omega
  · intro j hout hj
    have hle : j ≤ n := by
      by_contra hh
      exact hj (by rw [sectionPoly_coeff,if_neg hh])
    have hmod : (m*j+s)%p ≠ 0 := by
      intro hzj
      rcases hindices j hle hzj with he | he <;> omega
    rw [coefficient_weight hp hb hBp hsq hle]
    omega

/-- The first Mittag--Leffler family has an initial prime edge. -/
theorem first_edge (hp : p.Prime) (hb : Bounded B b) (hBp : B < p)
    (hm : 0 < m) (hmp : m < p) (hpn : p ≤ n) (hnp : n < 2*p)
    (hsq : m*n < p^2) :
    WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := m)
      (sectionPoly m 0 n b) 0 p 0 := by
  simpa using newton_edge (s := 0) hp hb hBp hm hmp hnp (by simpa using hsq)
    (j₀ := 0) hp.pos (by simpa using hpn) (by simp)

/-- The shifted family has a contact point in the required initial interval. -/
theorem shifted_contact (hp : p.Prime) (hm : 2 ≤ m) (hmp : m < p) :
    ∃ j₀ : ℕ, j₀ < p ∧ p ∣ m*j₀+1 ∧ m*j₀ ≤ (m-1)*p := by
  let : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := -(m : ZMod p)⁻¹
  let j₀ := z.val
  have hz : (m : ZMod p) ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff m p).mp
      (Nat.not_dvd_of_pos_of_lt (by omega : 0 < m) hmp)
  have he : ((m*j₀+1 : ℕ) : ZMod p)=0 := by
    simp [j₀,z,hz]
  have hd : p ∣ m*j₀+1 := (ZMod.natCast_eq_zero_iff _ _).mp he
  have hj : j₀ < p := ZMod.val_lt z
  refine ⟨j₀,hj,hd,?_⟩
  obtain ⟨t,ht⟩ := hd
  have htlt : t < m := by nlinarith
  have hmul := Nat.mul_le_mul_left p (show t ≤ m-1 by omega)
  nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ m)]

/-- The internal edge of the shifted Mittag--Leffler family. -/
theorem second_edge (hp : p.Prime) (hb : Bounded B b) (hBp : B < p)
    (hm : 2 ≤ m) (hmp : m < p) (hnp : n < 2*p)
    (hsq : m*n+1 < p^2) (hclose : (2*m-1)*p < m*n) :
    ∃ j₀ : ℕ, WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := m)
      (sectionPoly m 1 n b) j₀ (j₀+p) (-1) := by
  obtain ⟨j₀,hj₀,hd,hu⟩ := shifted_contact hp hm hmp
  refine ⟨j₀,?_⟩
  apply newton_edge hp hb hBp (by omega) hmp hnp hsq hj₀ ?_ hd
  have h₁ : m-1+1=m := by omega
  have h₂ : 2*m-1=m+(m-1) := by omega
  rw [h₂,add_mul] at hclose
  nlinarith

end TaylorGalois.Mittag
