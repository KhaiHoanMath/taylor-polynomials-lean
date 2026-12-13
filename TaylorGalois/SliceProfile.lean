import TaylorGalois.Slice
import TaylorGalois.ExtremalProgression
import TaylorGalois.PrimeSupplyThreshold

/-!
# Selecting the residue class for the quantitative exceptional bound

The basic congruence ensures j ≡ 1 modulo rad(b). We then impose the
conditions at 2 and 3 only when the corresponding prime is missing.
The conclusion holds for every nonnegative point of the progression,
including points before the first positive index.
-/

namespace TaylorGalois.Slice
open PrimeSupply Finset
open Extremal (scale)

def radical (b : ℕ) : ℕ := ∏ p ∈ b.primeFactors, p
def base (b : ℕ) : ℕ := b * radical b

variable {a : ℤ} {b r p : ℕ}

theorem base_dvd (b : ℕ) : base b ∣ modulus b := Nat.dvd_lcm_left _ _
theorem six_dvd (b : ℕ) : 6 ∣ modulus b := Nat.dvd_lcm_right _ _

private theorem base_pos (hb : 2 ≤ b) : 0 < base b :=
  Nat.mul_pos (by omega) (prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

private theorem base_coprime (h : r.Coprime b) : r.Coprime (base b) :=
  h.mul_right (h.of_dvd_right (Nat.prod_primeFactors_dvd _))

private theorem unit_trans {q : ℕ} (h : p ≡ r [MOD q]) (hr : r.Coprime q) :
    p.Coprime q := h.gcd_eq.trans hr

private theorem six_base {u : ℕ} (hb : u.Coprime (base b)) (ht : u.Coprime 2)
    (hs : u.Coprime 3) : u.Coprime (modulus b) :=
  (hb.mul_right (ht.mul_right hs)).of_dvd_right (Nat.lcm_dvd
    (dvd_mul_right (base b) 6) (dvd_mul_left 6 (base b)))

private theorem num_lt (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) : scale a b < b := by
  have h₁ := Extremal.scale_mul a b
  have h₂ := Extremal.modulus_ge ha hb
  have h₃ := Nat.mul_le_mul_left (scale a b) h₂
  omega

private theorem num_small (a : ℤ) (b : ℕ) : scale a b ≤ 2 := by
  unfold scale
  split <;> decide

/-- Solving the main congruence yields the extra factor rad(b) in the index. -/
theorem index_of_congruence
    (hr : (scale a b:ℤ)*r ≡ a+b [ZMOD (base b:ℤ)]) :
    ∃ j : ℤ, a + b*j = (scale a b:ℤ)*r ∧ j ≡ 1 [ZMOD (radical b:ℤ)] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hr.symm
  rw [base,Nat.cast_mul] at ht
  refine ⟨1 + (radical b:ℤ)*t,by linear_combination -ht,?_⟩
  exact Int.add_modulus_mul_modEq_iff.mpr (Int.ModEq.refl _)

private theorem index_base_coprime {j : ℤ} (hb : 2 ≤ b)
    (hj : j ≡ 1 [ZMOD (radical b:ℤ)]) : j.natAbs.Coprime (base b) := by
  apply base_coprime
  apply Nat.coprime_of_dvd
  intro p hp hpj hpb
  have hd : p ∣ radical b :=
    dvd_prod_of_mem (fun q => q) (Nat.mem_primeFactors.mpr ⟨hp,hpb,by omega⟩)
  have h1 := (hj.of_dvd (Int.natCast_dvd_natCast.mpr hd)).dvd_iff.mp
    (Int.natCast_dvd.mpr hpj)
  exact hp.not_dvd_one (by exact_mod_cast h1)


private theorem index_two {j : ℤ} (hp : p.Coprime (modulus b))
    (hj : a + b*j = (scale a b:ℤ)*p) (hc : j.natAbs.Coprime (base b)) :
    j.natAbs.Coprime 2 := by
  by_cases hb : 2 ∣ b
  · exact hc.of_dvd_right (hb.trans (dvd_mul_right _ _))
  have hop := Nat.coprime_two_right.mp
    (hp.of_dvd_right (dvd_trans (by decide : 2 ∣ 6) (six_dvd b)))
  rw [Nat.odd_iff] at hop
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro h
  have h2 : (2:ℤ) ∣ (scale a b:ℤ)*p-a := by
    rw [← hj, add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (by exact_mod_cast Int.natCast_dvd.mpr h : (2:ℤ) ∣ j) _
  unfold scale at h2
  split at h2 <;> rename_i ho <;> rw [Int.odd_iff] at ho <;> norm_num at h2 <;> omega

private theorem nonzero_three {c : ℕ} (h : p ≡ r [MOD 3])
    (hr : ¬ (3:ℤ) ∣ (c:ℤ)*r - a) : ¬ (3:ℤ) ∣ (c:ℤ)*p - a := by
  have h' : (p:ℤ) ≡ (r:ℤ) [ZMOD 3] := by exact_mod_cast Int.natCast_modEq_iff.mpr h
  exact ((h'.mul_left c).sub_right a).dvd_iff.not.mpr hr

/-- Any reduced class satisfying the prescribed two conditions works. -/
theorem profile_of_residue (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hu : r.Coprime (modulus b))
    (hr : (scale a b:ℤ)*r ≡ a+b [ZMOD (base b:ℤ)])
    (h3 : ¬3 ∣ base b → ¬ (3:ℤ) ∣ (scale a b:ℤ)*r - a) :
    Profile a b (scale a b) (modulus b) r := by
  have h2 : 2 ∣ modulus b := dvd_trans (by decide : 2 ∣ 6) (six_dvd _)
  refine ⟨hb,Extremal.scale_pos _ _,num_small _ _,num_lt ha hb,
    lt_of_lt_of_le (by omega) (le_modulus hb),h2,?_,hu,?_⟩
  · unfold scale
    split
    · exact one_dvd _
    · exact h2
  intro p hp
  have hpm := Int.natCast_modEq_iff.mpr (hp.of_dvd (base_dvd b))
  obtain ⟨j,hj,hjr⟩ := index_of_congruence ((hpm.mul_left _).trans hr)
  have hjb := index_base_coprime hb hjr
  refine ⟨j,hj,six_base hjb (index_two (unit_trans hp hu) hj hjb) ?_⟩
  by_cases hd : 3 ∣ base b
  · exact hjb.of_dvd_right hd
  apply Nat.Coprime.symm
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro h
  apply nonzero_three (hp.of_dvd (dvd_trans (by decide : 3 ∣ 6) (six_dvd _))) (h3 hd)
  rw [← hj, add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (by exact_mod_cast Int.natCast_dvd.mpr h : (3:ℤ) ∣ j) _


private theorem initial_class (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∃ r : ℕ, r.Coprime (base b) ∧ (scale a b:ℤ)*r ≡ a+b [ZMOD (base b:ℤ)] := by
  obtain ⟨x,hx⟩ : ∃ x : ℤ, (scale a b:ℤ)*x = a+b := by
    unfold scale
    split
    · exact ⟨a+b,by simp⟩
    · rename_i h
      rw [Int.odd_iff] at h
      exact ⟨(a+b)/2,by omega⟩
  let r := (x % (base b:ℤ)).toNat
  have hr : (r:ℤ) ≡ x [ZMOD (base b:ℤ)] := by
    unfold r
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (base_pos hb).ne'))]
    exact Int.mod_modEq _ _
  have hc : (scale a b:ℤ)*r ≡ a+b [ZMOD (base b:ℤ)] := hx ▸ hr.mul_left _
  refine ⟨r,base_coprime ?_,hc⟩
  obtain ⟨j,hj,_⟩ := index_of_congruence hc
  have h : IsCoprime a (b:ℤ) :=
    ha.isCoprime.of_isCoprime_of_dvd_left Int.dvd_natAbs_self
  have h' := h.add_mul_left_left j
  rw [hj] at h'
  exact h'.of_mul_left_right.natCoprime

private theorem extend_class {M u d : ℕ} (hu : u.Coprime M) (hp : p.Prime)
    (hd : d.Coprime p) :
    ∃ r, r ≡ u [MOD M] ∧ r.Coprime (M*p) ∧ (¬p ∣ M → r ≡ d [MOD p]) := by
  by_cases h : p ∣ M
  · exact ⟨u,.refl _,hu.mul_right (hu.of_dvd_right h),fun hn => (hn h).elim⟩
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr h).symm u d
  exact ⟨r,hr,(unit_trans hr hu).mul_right (unit_trans hr' hd),fun _ => hr'⟩

private theorem choose_three (a : ℤ) (b : ℕ) :
    ∃ d : ℕ, d.Coprime 3 ∧ ¬ (3:ℤ) ∣ (scale a b:ℤ)*d-a := by
  have h₁ := Extremal.scale_pos a b
  have h₂ := num_small a b
  by_cases h : (3:ℤ) ∣ (scale a b:ℤ)*1-a
  · exact ⟨2,by decide,by omega⟩
  · exact ⟨1,by decide,by simpa using h⟩


/-- A least nonnegative representative satisfying all the conditions
of the paper. The extra choice between the two nonzero residues modulo
three matters only when three does not divide the base modulus. -/
theorem exists_residue (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∃ r < modulus b, r.Coprime (modulus b) ∧
      (scale a b:ℤ)*r ≡ a+b [ZMOD (base b:ℤ)] ∧
      (¬3 ∣ base b → ¬ (3:ℤ) ∣ (scale a b:ℤ)*r - a) := by
  obtain ⟨u,hu,hc⟩ := initial_class ha hb
  obtain ⟨v,hv,hv',_⟩ := extend_class hu Nat.prime_two (by decide : Nat.Coprime 1 2)
  obtain ⟨d,hd,hd'⟩ := choose_three a b
  obtain ⟨w,hw,hw',hw₃⟩ := extend_class hv' Nat.prime_three hd
  have hu' : w.Coprime (modulus b) := by
    rw [mul_assoc] at hw'
    exact hw'.of_dvd_right (Nat.lcm_dvd (dvd_mul_right (base b) 6) (dvd_mul_left 6 (base b)))
  let r := w % modulus b
  have hr : r ≡ w [MOD modulus b] := Nat.mod_modEq _ _
  have he : r ≡ u [MOD base b] :=
    (hr.of_dvd (base_dvd _)).trans ((hw.of_dvd (dvd_mul_right _ _)).trans hv)
  refine ⟨r,Nat.mod_lt _ (lt_of_lt_of_le (by omega) (le_modulus hb)),unit_trans hr hu',
    ((Int.natCast_modEq_iff.mpr he).mul_left _).trans hc,?_⟩
  intro h3
  have hd₃ : ¬3 ∣ base b * 2 := fun h => (Nat.prime_three.dvd_mul.mp h).elim h3 (by decide)
  exact nonzero_three ((hr.of_dvd (dvd_trans (by decide : 3 ∣ 6) (six_dvd _))).trans
    (hw₃ hd₃)) hd'

/-- The profile supplied by the explicit modulus, with the congruence
retained for applications that need more than the index condition. -/
theorem exists_profile (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∃ r : ℕ, Profile a b (scale a b) (modulus b) r ∧
      (scale a b:ℤ)*r ≡ a+b [ZMOD (base b:ℤ)] := by
  obtain ⟨r,_,hu,hr,h3⟩ := exists_residue ha hb
  exact ⟨r,profile_of_residue ha hb hu hr h3,hr⟩

end TaylorGalois.Slice
