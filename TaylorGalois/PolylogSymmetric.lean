import TaylorGalois.PolylogAlternating
import TaylorGalois.PolylogDiscriminant
import TaylorGalois.SekiPrimorial

/-!
# Symmetry in every large degree of even weight, and every large even degree

The odd order of the discriminant is detected in the second prime
interval for even k, and in the first interval for k odd and n even.
The unramifiedness assumption ensures that the odd order persists
over the specified number field.
-/

open Polynomial Filter Finset
namespace TaylorGalois.Polylog
open Reciprocal Central

variable {c : ℚ} {p q k n : ℕ}

/-- An elementary source of primes for the two exceptional indices. -/
theorem second_prime (hn : 2^82 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2*p < n ∧ n < 3*p := by
  have hl := Primes.prime_lower (show 2^80 ≤ (n-1)/2 by omega)
  have hu := Primes.primorial_refined (show 2^60 ≤ n/3 by omega)
  by_contra! h
  apply hl.not_ge
  have hm : primorial ((n-1)/2) ≤ primorial (n/3) := by
    unfold primorial
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      have := mem_range.mp h₁
      have := h p h₂ (by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),h₂⟩
    · exact fun p hp _ => (mem_filter.mp hp).2.pos
  exact hm.trans (hu.trans (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem even_cast {a : ℕ} (h : Even a) : Even (a:ℤ) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,by omega⟩

private theorem odd_cast {a : ℕ} (h : Odd a) : Odd (a:ℤ) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,by omega⟩

theorem odd_order (hc : c ≠ 0) (hk : 0 < k) (hb : Ready c k n)
    (h₁ : 3*k ≤ n) (h₂ : 3*c.num.natAbs ≤ n) (h₃ : 3*c.den ≤ n)
    (hev : Even k ∨ Even n) :
    ∃ p : ℕ, p.Prime ∧ n/3 < p ∧ (L c k n).discr ≠ 0 ∧
      Odd (padicValRat p (L c k n).discr) := by
  have hn := hb.large
  rcases Nat.even_or_odd k with he|ho
  · obtain ⟨p,hp,hl,hr⟩ := second_prime hn
    have hk₂ : 2 ≤ k := by obtain ⟨a,ha⟩ := he; omega
    have hu : padicValRat p c = 0 := by
      have ha : ¬ p ∣ c.num.natAbs := Nat.not_dvd_of_pos_of_lt
        (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc)) (by omega)
      have hd : ¬ p ∣ c.den := Nat.not_dvd_of_pos_of_lt c.den_pos (by omega)
      simp [padicValRat,padicValInt,padicValNat.eq_zero_of_not_dvd ha,
        padicValNat.eq_zero_of_not_dvd hd]
    have w : Test c k n p (2*p) :=
      ⟨hp,hk,by omega,hl,by omega,.inr ⟨rfl,hk₂⟩,hu⟩
    obtain ⟨hd,hd'⟩ := w.discriminant hc
    refine ⟨p,hp,by omega,hd,?_⟩
    rw [hd',show ((2*p:ℕ):ℤ)-p = p by omega]
    exact ((even_cast he).neg.mul_right _).sub_odd
      ((odd_sub_one.mpr (even_cast he)).mul (odd_cast (hp.odd_of_ne_two (by omega))))
  have he := hev.resolve_left (Nat.not_even_iff_odd.mpr ho)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (lt_trans (by omega) (primes_card hn))
  obtain ⟨hl,hr,hprime⟩ := mem_primes.mp hp
  have w : Test c k n p p :=
    ⟨hprime,hk,by omega,by omega,by omega,.inl rfl,val_constant hc hb hp⟩
  obtain ⟨hd,hd'⟩ := w.discriminant hc
  refine ⟨p,hprime,by omega,hd,?_⟩
  rw [hd',sub_self,mul_zero,sub_zero]
  exact (odd_cast ho).neg.mul (odd_sub_one.mpr (even_cast he))

variable (F : Type*) [Field F] [NumberField F]

theorem symmetric (hc : c ≠ 0) (hk : 0 < k) (hb : Ready c k n)
    (h₁ : 3*k ≤ n) (h₂ : 3*c.num.natAbs ≤ n) (h₃ : 3*c.den ≤ n)
    (hu : UnramifiedAbove F (n/3)) (hev : Even k ∨ Even n) :
    let f := (L c k n).map (Rat.castHom F)
    Irreducible f ∧ Central.image f = ⊤ := by
  classical
  let f := (L c k n).map (Rat.castHom F)
  have : Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  obtain ⟨hi,ha⟩ := alternating F hc hk hb (fun p hp h => hu p hp (by omega))
  have hn : 0 < (L c k n).natDegree := by rw [degree hc]; have := hb.large; omega
  have hd : 0 < f.natDegree :=
    hn.trans_eq (natDegree_map_eq_of_injective (Rat.castHom F).injective _).symm
  refine ⟨hi, (Sign.galois_image_of_alternating_containment
    (E := f.SplittingField) f hi.separable hd ha).2 ?_⟩
  obtain ⟨p,hp,hpn,h₀,ho⟩ := odd_order hc hk hb h₁ h₂ h₃ hev
  obtain ⟨v,hv⟩ := exists_order F hp (hu p hp hpn)
  unfold f
  rw [discr_map_field _ _ hn]
  rintro ⟨u,he⟩
  have hne : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at he
    exact (Rat.cast_ne_zero.mpr h₀) he
  have he' : v.val (((L c k n).discr : ℚ) : F) = v.val (u*u) := congrArg v.val he
  rw [v.mul hne hne,hv _ h₀] at he'
  obtain ⟨a,ha⟩ := ho
  omega

/-- Proposition 4.24 in the parity ranges with an odd local order.
In particular all sufficiently large degrees have symmetric group
for even k, and the same holds in even degrees for odd k. -/
theorem eventually_symmetric (hc : c ≠ 0) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, Even k ∨ Even n →
      let f := (L c k n).map (Rat.castHom F)
      Irreducible f ∧ Central.image f = ⊤ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_unramifiedAbove F)
  filter_upwards [eventually_ready c k, eventually_ge_atTop (3*k),
    eventually_ge_atTop (3*c.num.natAbs), eventually_ge_atTop (3*c.den),
    eventually_ge_atTop (3*N)] with n hb h₁ h₂ h₃ hn hev
  exact symmetric F hc hk hb h₁ h₂ h₃ (hN _ (by omega)) hev

theorem even_weight (hc : c ≠ 0) (hk : 0 < k) (he : Even k) :
    ∀ᶠ n : ℕ in atTop, Central.image ((L c k n).map (Rat.castHom F)) = ⊤ := by
  filter_upwards [eventually_symmetric F hc hk] with n h
  exact (h (.inl he)).2

open scoped Classical

/-- The O(1) exceptional bound in the even-weight case. -/
theorem even_weight_count (hc : c ≠ 0) (hk : 0 < k) (he : Even k) :
    ∃ B : ℕ, ∀ X : ℕ,
      ((Icc 1 X).filter (fun n =>
        Central.image ((L c k n).map (Rat.castHom F)) ≠ ⊤)).card ≤ B := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (even_weight F hc hk he)
  refine ⟨B,fun X => ?_⟩
  apply le_trans (b:=(range B).card) _ (card_range B).le
  apply card_le_card
  intro n hn
  exact mem_range.mpr (lt_of_not_ge fun h => (mem_filter.mp hn).2 (hB n h))

end TaylorGalois.Polylog
