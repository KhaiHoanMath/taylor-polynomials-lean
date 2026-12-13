import TaylorGalois.PrimeSupplyAP
import TaylorGalois.PrimeSupplyRough
import Mathlib.Data.ZMod.Units

/-!
# Keeping witness indices away from a fixed divisor

For a prime divisor ℓ of the forbidden modulus, choose the residue of j
modulo ℓ first. If ℓ = 2 and a+b is even, use a+bj = 2p to obtain odd j.
-/

namespace TaylorGalois.PrimeSupply
open Reciprocal Finset Filter

variable {a : ℤ} {b m n p j l : ℕ}

/-- Choose a reduced prime class modulo bℓ giving indices prime to ℓ. -/
private lemma select_class (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hl : l.Prime) :
    ∃ (c : ℕ) (z t : ℤ), 0 < c ∧ c ≤ 2 ∧ c < b ∧
      (c:ℤ)*z = a + b*t ∧ ¬(l:ℤ) ∣ t ∧ IsUnit (z : ZMod (b*l)) := by
  have hab : IsCoprime a (b:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr h
  have unit (c z t : ℤ) (he : c*z = a+b*t) (hz : ¬ (l:ℤ) ∣ z) :
      IsUnit (z : ZMod (b*l)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_mul, isCoprime_comm]
    refine IsCoprime.mul_right (IsCoprime.of_mul_left_right (x := c) ?_) ?_
    · rw [he]
      obtain ⟨x, y, hh⟩ := hab
      exact ⟨x, y-x*t, by linear_combination hh⟩
    · apply IsCoprime.symm
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      have hk := hl.coprime_iff_not_dvd.mpr
        (show ¬l ∣ z.natAbs by simpa [← Int.natAbs_dvd_natAbs] using hz)
      exact hk
  have hl2 := hl.two_le
  by_cases he : (l:ℤ) ∣ a + b
  · have hne : ¬(l:ℤ) ∣ (b:ℤ) := by
      intro hd
      have hh := hab.isUnit_of_dvd' (by simpa using dvd_sub he hd) hd
      rw [Int.isUnit_iff] at hh
      omega
    by_cases hl' : l = 2
    · subst l
      have hb' : 2 < b := by omega
      obtain ⟨z, hz⟩ := he
      by_cases hd : ((2:ℕ) : ℤ) ∣ z
      · have hz' : ¬ ((2:ℕ) : ℤ) ∣ z + b := fun h' ↦ hne (by simpa using dvd_sub h' hd)
        exact ⟨2, z+b, 3, by decide, le_rfl, hb', by omega, by decide,
          unit 2 (z+b) 3 (by omega) hz'⟩
      · exact ⟨2, z, 1, by decide, le_rfl, hb', by omega, by decide,
          unit 2 z 1 (by omega) hd⟩
    · refine ⟨1, a+b+b, 2, by decide, by decide, by omega, by ring, ?_,
        unit 1 (a+b+b) 2 (by ring) (fun h' ↦ hne (by simpa using dvd_sub h' he))⟩
      intro hd
      have : l ∣ 2 := by exact_mod_cast hd
      have := Nat.le_of_dvd (by decide : 0 < 2) this
      omega
  · refine ⟨1, a+b, 1, by decide, by decide, by omega, by ring, ?_,
      unit 1 (a+b) 1 (by ring) he⟩
    intro hd
    have : l ∣ 1 := by exact_mod_cast hd
    have := Nat.dvd_one.mp this
    omega


/-- An interior index with a short complementary cycle that cannot divide
the degree. Here C specifies the fixed margin above the degree. -/
structure ShortWitness (a : ℤ) (b C n p j : ℕ) : Prop extends Witness a b n p j where
  margin : n + C < p
  lower : 2 ≤ j
  upper : j + 2 ≤ n
  short : 4*(n-j)+7 ≤ n
  not_dvd_degree : ¬(n-j) ∣ n

private lemma short_range {n j : ℕ} (hn : 100 ≤ n)
    (hj : 80*n < 100*j) (hk : 100*j ≤ 83*n) :
    2 ≤ j ∧ j+2 ≤ n ∧ 4*(n-j)+7 ≤ n ∧ ¬(n-j) ∣ n := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  rintro ⟨d, hd⟩
  rcases le_or_gt d 5 with h | h
  · have := Nat.mul_le_mul_left (n-j) h
    omega
  · have := Nat.mul_le_mul_left (n-j) h
    omega

private lemma of_progression {C c : ℕ} {z t : ℤ} (hb : 2 ≤ b)
    (hc : 0 < c) (hc' : c ≤ 2) (hcb : c < b)
    (he : (c:ℤ)*z = a + b*t) (ht : ¬(l:ℤ) ∣ t)
    (hn : 100*(a.natAbs+b+C+1) ≤ n)
    (hp : p.Prime) (hp₁ : 81*b*n < 100*c*p) (hp₂ : 100*c*p ≤ 82*b*n)
    (hz : (p : ZMod (b*l)) = z) :
    ∃ j, ShortWitness a b C n p j ∧ ¬ l ∣ j := by
  have hl : n + C < p := by
    have hcb' : 3*c ≤ 2*b := by omega
    have h := Nat.mul_le_mul_right n hcb'
    have hs := Nat.mul_le_mul_left c (show 100*C ≤ n by omega)
    apply (mul_lt_mul_iff_right₀ hc).mp
    linarith only [h, hs, hp₁, Nat.zero_le (c*n)]
  have hz' : (z : ZMod (b*l)) = ((p : ℤ) : ZMod (b*l)) := by simpa using hz.symm
  obtain ⟨k, hk⟩ := ((ZMod.intCast_eq_intCast_iff _ _ _).mp hz').dvd
  rw [Nat.cast_mul] at hk
  let i := t + (l:ℤ)*(c*k)
  have hspec : a + b*i = (c:ℤ)*p := by
    dsimp [i]
    linear_combination -he - (c:ℤ)*hk
  have hb' : 0 < (b:ℤ) := by omega
  have ha : 100*a ≤ (b:ℤ)*n ∧ -(100*a) ≤ (b:ℤ)*n := by
    have h : (n:ℤ) ≤ (b:ℤ)*n := le_mul_of_one_le_left (by omega) (by omega)
    omega
  have h₁ : 80*(n:ℤ) < 100*i := by
    have h₁ : 81*(b:ℤ)*n < 100*(c:ℤ)*p := by exact_mod_cast hp₁
    apply (mul_lt_mul_iff_right₀ hb').mp
    linarith only [h₁,ha.1,hspec]
  have h₂ : 100*i ≤ 83*(n:ℤ) := by
    have h₂ : 100*(c:ℤ)*p ≤ 82*(b:ℤ)*n := by exact_mod_cast hp₂
    apply (mul_le_mul_iff_right₀ hb').mp
    linarith only [h₂,ha.2,hspec]
  have hi : (i.toNat:ℤ) = i := Int.toNat_of_nonneg (by omega)
  obtain ⟨h₃,h₄,h₅,h₆⟩ := short_range (j := i.toNat) (n := n)
    (by omega) (by omega) (by omega)
  have hnd {x : ℕ} (hx : 0 < x) (hxp : x ≤ n) : ¬(p:ℤ) ∣ x := by
    intro hd
    have : p ≤ x := Nat.le_of_dvd hx (by exact_mod_cast hd)
    omega
  refine ⟨i.toNat, ⟨⟨hp, by omega, hnd (by omega) (by omega), by omega, by omega,
    c, hnd hc (by omega), by rwa [hi]⟩,hl,h₃,h₄,h₅,h₆⟩, ?_⟩
  intro hd
  have hd' : (l:ℤ) ∣ (i.toNat:ℤ) := by exact_mod_cast hd
  rw [hi] at hd'
  exact ht ((dvd_add_left (dvd_mul_right _ _)).mp hd')


/-- Exponentially many bits of primes give short complementary cycles and
an index avoiding a given, fixed divisor m. -/
theorem fixed_product (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hm : 2 ≤ m) (C : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ p ∈ S, ∃ j, ShortWitness a b C n p j ∧ ¬m ∣ j) ∧
      δ * n < Real.log (∏ p ∈ S, (p : ℝ)) := by
  have hl := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨c,z,t,hc,hc',hcb,he,ht,hz⟩ := select_class h hb hl
  have hb' : 0 < b := by omega
  have hl' := hl.pos
  have : NeZero (b*m.minFac) := ⟨by positivity⟩
  have hlt : (81:ℝ)*b/(100*c) < 82*b/(100*c) :=
    (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith [Nat.cast_pos (α:=ℝ) |>.mpr hb'])
  obtain ⟨δ,hd,hs⟩ := eventually_primes_product _ hz (by positivity) hlt
  refine ⟨δ,hd,?_⟩
  filter_upwards [hs, eventually_ge_atTop (100*(a.natAbs+b+C+1))] with n hS hn
  obtain ⟨S,hp,hprod⟩ := hS
  refine ⟨S, ?_, hprod⟩
  intro p hpm
  obtain ⟨hp',h₁,h₂,h₃⟩ := hp p hpm
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_comm (p:ℝ)] at h₁
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (p:ℝ)] at h₂
  obtain ⟨j,w,hj⟩ := of_progression hb hc hc' hcb he ht hn hp'
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) h₃
  exact ⟨j,w,fun hdj ↦ hj ((Nat.minFac_dvd m).trans hdj)⟩

end TaylorGalois.PrimeSupply
