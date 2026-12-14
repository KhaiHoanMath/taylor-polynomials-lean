import TaylorGalois.FactorialShiftDensity
import TaylorGalois.FactorialNewtonOrder

/-!
# Newton edges of positive factorial shifts

These are the two actual coefficient polygons used in the shifted
exponential Galois argument.  The initial edge has denominator `p-s`,
and the next edge has denominator `p`.  In particular, the second edge
already proves divisibility of the actual splitting-field group order;
no irreducibility or local-cycle hypothesis is supplied as an assumption.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Reciprocal Tail Factorial
open scoped Classical

private theorem shifted_ones_bounded : Bounded 1 (fun _ => 1) := by
  exact ⟨by simp, by simp, by simp⟩

/-- The exact rational coefficient orders below the square of the prime. -/
theorem shifted_coeff_val {s n p j : ℕ} (hp : p.Prime)
    (hsq : n+s < p^2) (hj : j ≤ n) :
    padicValRat p ((shiftedExpSection s n).coeff j) = -((j+s)/p : ℕ) := by
  simpa only [shiftedExpSection, one_mul] using
    sectionPoly_coeff_val (m := 1) (s := s) (n := n) hp shifted_ones_bounded hp.one_lt
      (by simpa only [one_mul] using hsq) hj

private theorem shifted_coeff_ne {s n j : ℕ} (hj : j ≤ n) :
    (shiftedExpSection s n).coeff j ≠ 0 :=
  sectionPoly_coeff_ne (by simp) hj

private theorem shifted_index_le {s n j : ℕ}
    (hj : (shiftedExpSection s n).coeff j ≠ 0) : j ≤ n := by
  by_contra hn
  exact hj (by rw [shiftedExpSection, sectionPoly_coeff, if_neg hn])

private theorem shifted_weight {s n p j : ℕ} (hp : p.Prime)
    (hsq : n+s < p^2) (hj : j ≤ n) (d : ℕ) :
    coefficientWeight (@pOrder p ⟨hp⟩) (a := d) (b := 1)
      (shiftedExpSection s n) j = -(d : ℤ)*((j+s)/p : ℕ)+j := by
  unfold coefficientWeight
  change (d : ℤ)*padicValRat p ((shiftedExpSection s n).coeff j)+1*j=_
  rw [shifted_coeff_val hp hsq hj]
  ring

/-- For a positive shift, the first edge ends at `p-s`.  Its slope is
`-1/(p-s)`, independently of how many later multiples of `p` occur. -/
theorem shifted_initial_edge {s n p : ℕ} (hp : p.Prime)
    (hs : 0 < s) (hsp : s < p) (hpn : p ≤ n+s) (hsq : n+s < p^2) :
    WeightInterval (@pOrder p ⟨hp⟩) (a := (p-s : ℕ)) (b := 1)
      (shiftedExpSection s n) 0 (p-s) 0 := by
  have hdn : p-s ≤ n := by omega
  have hds : p-s+s=p := Nat.sub_add_cancel hsp.le
  have hdcast : ((p-s : ℕ) : ℤ)=(p : ℤ)-s := by omega
  have hweight (j : ℕ) (hj : j ≤ n) :
      0 ≤ coefficientWeight (@pOrder p ⟨hp⟩) (a := (p-s : ℕ)) (b := 1)
        (shiftedExpSection s n) j ∧
      (coefficientWeight (@pOrder p ⟨hp⟩) (a := (p-s : ℕ)) (b := 1)
        (shiftedExpSection s n) j=0 → j=0 ∨ j=p-s) := by
    rw [shifted_weight hp hsq hj, hdcast]
    have hmod := Nat.mod_add_div (j+s) p
    have hmodz : (((j+s)%p : ℕ) : ℤ)+(p : ℤ)*((j+s)/p : ℕ)=(j : ℤ)+s := by
      exact_mod_cast hmod
    have hrem : (0 : ℤ) ≤ ((j+s)%p : ℕ) := by positivity
    by_cases ht : (j+s)/p=0
    · rw [ht]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      exact ⟨by positivity, fun h => Or.inl (by exact_mod_cast h)⟩
    · have ht1 : (1 : ℤ) ≤ ((j+s)/p : ℕ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ht)
      have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
      have hmul : (0 : ℤ) ≤ (s : ℤ)*(((j+s)/p : ℕ)-1) := mul_nonneg (by positivity) (by omega)
      refine ⟨by nlinarith, ?_⟩
      intro he
      have ht2 : ((j+s)/p : ℕ)=1 := by
        have hq : (((j+s)/p : ℕ) : ℤ) ≤ 1 := by nlinarith
        omega
      right
      rw [ht2] at he
      norm_num at he
      omega
  refine ⟨shifted_coeff_ne (by omega), shifted_coeff_ne hdn, ?_, ?_, ?_, ?_⟩
  · rw [shifted_weight hp hsq (by omega), zero_add, Nat.div_eq_of_lt hsp]
    simp
  · rw [shifted_weight hp hsq hdn, hds, Nat.div_self hp.pos]
    simp
  · intro j hj
    exact (hweight j (shifted_index_le hj)).1
  · intro j hout hj
    have hw := hweight j (shifted_index_le hj)
    have hn : coefficientWeight (@pOrder p ⟨hp⟩) (a := (p-s : ℕ)) (b := 1)
        (shiftedExpSection s n) j ≠ 0 := by
      intro hz
      rcases hw.2 hz with h | h <;> omega
    omega

/-- In the range `2p ≤ n+s < 3p`, the second Newton edge has exactly
its two contact points `p-s` and `2p-s` and slope `-1/p`. -/
theorem shifted_second_edge {s n p : ℕ} (hp : p.Prime)
    (hs : 0 < s) (hsp : s < p) (hlo : 2*p ≤ n+s)
    (hhi : n+s < 3*p) (hsq : n+s < p^2) :
    WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := 1)
      (shiftedExpSection s n) (p-s) (2*p-s) (-(s : ℤ)) := by
  have hdn : 2*p-s ≤ n := by omega
  have hd1 : p-s+s=p := Nat.sub_add_cancel hsp.le
  have hd2 : 2*p-s+s=2*p := Nat.sub_add_cancel (by omega)
  have hw (j : ℕ) (hj : j ≤ n) :
      coefficientWeight (@pOrder p ⟨hp⟩) (a := p) (b := 1)
        (shiftedExpSection s n) j = ((j+s)%p : ℕ)-(s : ℤ) := by
    rw [shifted_weight hp hsq hj]
    have hmod := Nat.mod_add_div (j+s) p
    have hmodz : (((j+s)%p : ℕ) : ℤ)+(p : ℤ)*((j+s)/p : ℕ)=(j : ℤ)+s := by
      exact_mod_cast hmod
    linarith
  have hcontact (j : ℕ) (hj : j ≤ n) (hz : (j+s)%p=0) :
      j=p-s ∨ j=2*p-s := by
    have hd := Nat.mod_add_div (j+s) p
    have hq : (j+s)/p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    have hq0 : (j+s)/p ≠ 0 := by
      intro hh
      rw [hz, hh] at hd
      simp only [mul_zero, add_zero] at hd
      omega
    have hc : (j+s)/p=1 ∨ (j+s)/p=2 := by
      have h : ((j+s)/p : ℕ) ≤ 2 := Nat.le_of_lt_succ hq
      interval_cases hqv : ((j+s)/p : ℕ) <;> simp_all
    rcases hc with h | h
    · rw [hz, h] at hd
      simp only [zero_add, mul_one] at hd
      left
      omega
    · rw [hz, h] at hd
      simp only [zero_add] at hd
      right
      omega
  refine ⟨shifted_coeff_ne (by omega), shifted_coeff_ne hdn, ?_, ?_, ?_, ?_⟩
  · rw [hw _ (by omega), hd1, Nat.mod_self]
    simp
  · rw [hw _ hdn, hd2, Nat.mul_mod_left]
    simp
  · intro j hj
    rw [hw j (shifted_index_le hj)]
    omega
  · intro j hout hj
    have hjn := shifted_index_le hj
    have hz : (j+s)%p ≠ 0 := by
      intro hz
      rcases hcontact j hjn hz with h | h <;> omega
    rw [hw j hjn]
    omega

/-- The second edge gives an actual prime divisor of the splitting-field
Galois group of every shifted section in the stated range. -/
theorem shifted_prime_dvd_galois_order {s n p : ℕ} (hp : p.Prime)
    (hs : 0 < s) (hsp : s < p) (hlo : 2*p ≤ n+s)
    (hhi : n+s < 3*p) (hsq : n+s < p^2) :
    p ∣ Nat.card (shiftedExpSection s n).Gal := by
  exact edge_prime_dvd_order hp (by decide) hp.one_lt
    (shifted_coeff_ne (by omega)) (shifted_second_edge hp hs hsp hlo hhi hsq)
    (by omega)

end TaylorGalois.Mittag
