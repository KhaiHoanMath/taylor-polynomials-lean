import TaylorGalois.PolylogSections
import TaylorGalois.CentralSign
import TaylorGalois.PermutationGalois

/-!
# Eventual alternating containment for rational polylogarithm sections

The denominator of the left Newton slope is the prime itself. The
ramification-index argument uses the integer order at a place of the
splitting field. In particular, it does not require tame ramification.
-/

open Polynomial Filter NumberField
namespace TaylorGalois.Polylog
open Reciprocal Central

variable {c : ℚ} {n p k : ℕ} (F : Type*) [Field F] [NumberField F]

private theorem relative_order {f : ℚ[X]} (hp : p.Prime) (hk : 0 < k) (hkp : k < p)
    (he : Edge (@pOrder p ⟨hp⟩) f p k)
    (hu : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2)
    (K : Type*) [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (hs : (f.map (algebraMap ℚ K)).Splits) : p ∣ Nat.card Gal(K/F) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP,e,he',hd,hv⟩ := index_dvd_relative F K hp hu
  let v := orderOfValuation (P.valuation K)
  let g := f.map (algebraMap ℚ K)
  have vo (i : ℕ) (hi : f.coeff i ≠ 0) :
      v.val (g.coeff i) = (e : ℤ) * (pOrder p).val (f.coeff i) := by
    rw [show g = f.map (algebraMap ℚ K) from rfl, coeff_map]
    change (orderOfValuation (P.valuation K)).val (f.coeff i : K) =
      (e : ℤ) * padicValRat p (f.coeff i)
    rw [scaled_order K P hp hP _ hi, hv]
  have hn (i : ℕ) : g.coeff i ≠ 0 ↔ f.coeff i ≠ 0 := by simp [g]
  have hc := (hn 0).mpr he.constant_ne
  have hj := (hn p).mpr he.special_ne
  have hv₀ : v.val (g.coeff 0) = 0 := by rw [vo 0 he.constant_ne, he.constant_val,mul_zero]
  have hvj : v.val (g.coeff p) = -((e*k:ℕ):ℤ) := by
    rw [vo p he.special_ne, he.special_val, Nat.cast_mul,mul_neg]
  obtain ⟨x,hr,hx,hx'⟩ := exists_positive_root v hs hc hv₀ hj
    (by rw [hvj]; have := Nat.mul_pos he' hk; omega)
  have hd' : p ∣ e*k := by
    refine left_index_dvd_of_root v hc hv₀ hj hvj ?_ hr hx hx'
    intro i hi hne
    have h := (hn i).mp hne
    rw [vo i h]
    exact .inl (mul_nonneg (Int.natCast_nonneg _) (he.integral i hi h))
  exact ((hp.dvd_mul.mp hd').resolve_right (Nat.not_dvd_of_pos_of_lt hk hkp)).trans hd

theorem order (hc : c ≠ 0) (hk : 0 < k) (hb : Ready c k n)
    (hu : UnramifiedAbove F (n/2)) (hp : p ∈ primes n) :
    p ∣ Nat.card ((L c k n).map (Rat.castHom F)).Gal := by
  let f := (L c k n).map (Rat.castHom F)
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite F K
  have : Normal F K := SplittingField.instNormal f
  have : IsGalois F K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨hl,_,hprime⟩ := mem_primes.mp hp
  have : Fact p.Prime := ⟨hprime⟩
  have h : Edge (pOrder p) (L c k n) p k := by
    have e := section_edge hc hb hp (pOrder p) (fun x _ => by simp [pOrder])
    simpa using e
  apply relative_order F hprime hk (by have := hb.weight; omega) h
    (hu p hprime (by omega)) K
  have hs : (f.map (algebraMap F K)).Splits := SplittingField.splits _
  unfold f at hs
  rw [Polynomial.map_map, show (algebraMap F K).comp (Rat.castHom F) =
    algebraMap ℚ K from Subsingleton.elim _ _] at hs
  exact hs

/-- Uniform version with numerical conditions and a ramification cutoff. -/
theorem alternating (hc : c ≠ 0) (hk : 0 < k) (hb : Ready c k n)
    (hu : UnramifiedAbove F (n/2)) :
    let f := (L c k n).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f := by
  classical
  let f := (L c k n).map (Rat.castHom F)
  have : Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have h := irreducible F hc hk hb hu
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective (Rat.castHom F).injective _).trans (degree hc _ _)
  have hn := hb.large
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (lt_trans (by omega) (primes_card hn))
  obtain ⟨hl,hr,hprime⟩ := mem_primes.mp hp
  exact ⟨h,(gal_alternating_iff_large_prime_dvd (E := f.SplittingField) f h h.separable
    hprime (by omega) (by omega)).mpr (order F hc hk hb hu hp)⟩

/-- Proposition 4.24, first assertion, for every nonzero rational c,
every positive integral weight k and every fixed number field F. -/
theorem eventually_alternating (hc : c ≠ 0) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, let f := (L c k n).map (Rat.castHom F)
      Irreducible f ∧ alt f ≤ image f := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_unramifiedAbove F)
  filter_upwards [eventually_ready c k, eventually_ge_atTop (2*N)] with n hb hn
  exact alternating F hc hk hb (hN _ (by omega))

end TaylorGalois.Polylog
