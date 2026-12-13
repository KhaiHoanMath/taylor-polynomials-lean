import TaylorGalois.RandomSmallNoncyclotomicRapid
import TaylorGalois.RandomCyclotomicSmallFactors
import TaylorGalois.RandomIntegerFactorExtraction

/-!
# Power-saving exclusion of small integer factors

Every strictly positive normalized law on the interval {1,…,L}, L≥2,
has probability at most 9 n^(-1/10), eventually, of a monic irreducible
integer factor of degree at most floor(n^(1/10)). This is an actual finite
probability bound and has no Mahler, concentration, or Fourier-test premise.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped Classical BigOperators Topology

/-- Existence of a monic rationally irreducible integer factor in the small
range. Irreducibility ensures that its degree is positive. -/
def SmallIntegerFactor {L n : ℕ} (D : ℕ) (a : Fin n → Fin L) : Prop :=
  ∃ J : ℤ[X], J.Monic ∧ Irreducible (J.map (Int.castRingHom ℚ)) ∧
    J.natDegree≤D ∧ J ∣ monicPolynomial (R := ℤ) a

/-- Any nonconstant monic integer divisor in the small range supplies an
irreducible divisor in the same range. -/
theorem smallIntegerFactor_of_monic_divisor {L n D : ℕ} {a : Fin n → Fin L}
    {f : ℤ[X]} (hm : f.Monic) (hpos : 1≤f.natDegree)
    (hdeg : f.natDegree≤D) (hdiv : f ∣ monicPolynomial (R := ℤ) a) :
    SmallIntegerFactor D a := by
  obtain ⟨J,hJ,hJi,hJd,hJf⟩ := exists_monic_irreducible_integral_factor hm hpos
  exact ⟨J,hJ,hJi,hJd.trans hdeg,hJf.trans hdiv⟩

/-- The event can equivalently be stated using arbitrary nonconstant monic
integer divisors; the irreducible-factor definition loses no cases. -/
theorem smallIntegerFactor_iff_monic_divisor {L n D : ℕ} {a : Fin n → Fin L} :
    SmallIntegerFactor D a ↔ ∃ f : ℤ[X], f.Monic ∧ 1≤f.natDegree ∧
      f.natDegree≤D ∧ f ∣ monicPolynomial (R := ℤ) a := by
  constructor
  · rintro ⟨J,hJ,hJi,hJd,hJf⟩
    refine ⟨J,hJ,?_,hJd,hJf⟩
    have hh := hJi.natDegree_pos
    rwa [hJ.natDegree_map] at hh
  · rintro ⟨f,hm,hpos,hdeg,hdiv⟩
    exact smallIntegerFactor_of_monic_divisor hm hpos hdeg hdiv

theorem smallIntegerFactor_cases {L n D : ℕ} {a : Fin n → Fin L}
    (ha : SmallIntegerFactor D a) :
    SmallNoncyclotomicFactor D a ∨ SmallCyclotomicFactor D a := by
  obtain ⟨J,hJ,hi,hd,hdiv⟩ := ha
  by_cases hc : OdlyzkoPoonen.HasCyclotomicDivisor J
  · right
    obtain ⟨k,hk,hkj⟩ := hc
    refine ⟨k,hk,?_,hkj.trans hdiv⟩
    have h := (natDegree_le_of_dvd hkj hJ.ne_zero).trans hd
    simpa only [natDegree_cyclotomic] using h
  · exact Or.inl ⟨J,hJ,hi,hc,hd,hdiv⟩

theorem smallIntegerFactor_mass_le_parts {L n D : ℕ} {p : Fin L → ℝ}
    (hp : ∀ a,0≤p a) :
    eventMass (vectorMass (fun _ : Fin n => p)) (SmallIntegerFactor D) ≤
      eventMass (vectorMass (fun _ : Fin n => p)) (SmallNoncyclotomicFactor D)+
      eventMass (vectorMass (fun _ : Fin n => p)) (SmallCyclotomicFactor D) := by
  unfold eventMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hmass := vectorMass_nonneg (fun _ => hp) a
  by_cases ha : SmallIntegerFactor D a
  · rw [if_pos ha]
    rcases smallIntegerFactor_cases ha with h | h
    · rw [if_pos h]
      split <;> linarith
    · rw [if_pos h]
      split <;> linarith
  · rw [if_neg ha]
    split <;> split <;> linarith

/-- BSK Section 7's required small-factor exclusion, proved for every
strictly positive finite interval law. -/
theorem positive_law_small_integer_factor_eventually {L : ℕ} (hL : 2≤L)
    {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) :
    ∀ᶠ n : ℕ in atTop,
      eventMass (vectorMass (fun _ : Fin n => p))
        (SmallIntegerFactor (smallIntegerFactorCutoff n))≤9/(n:ℝ)^(1/10:ℝ) := by
  have hnon := positive_law_small_noncyclotomic_rapid hL hp hs 1
  have hcyc := positive_law_small_cyclotomic_eventually hL hp hs
  filter_upwards [hnon.eventually_le_const (by norm_num : (0:ℝ)<1),hcyc,
    eventually_ge_atTop 1] with n hnon hcyc hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hx : (0:ℝ)<(n:ℝ)^(1/10:ℝ) := Real.rpow_pos_of_pos hnR _
  have hpower : (n:ℝ)^(1/10:ℝ)≤n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn : (1:ℝ)≤n) (by norm_num : (1/10:ℝ)≤1)
  have hnon' : eventMass (vectorMass (fun _ : Fin n => p))
      (SmallNoncyclotomicFactor (smallIntegerFactorCutoff n))≤1/(n:ℝ)^(1/10:ℝ) := by
    apply le_trans ((le_div_iff₀ hnR).mpr (by simpa only [pow_one,mul_comm] using hnon))
    exact div_le_div_of_nonneg_left (by norm_num) hx hpower
  calc
    _ ≤ _ := smallIntegerFactor_mass_le_parts (fun a => (hp a).le)
    _ ≤ 1/(n:ℝ)^(1/10:ℝ)+8/(n:ℝ)^(1/10:ℝ) := add_le_add hnon' hcyc
    _ = _ := by ring

/-- The same probability bound with an explicit existential starting degree. -/
theorem positive_law_small_integer_factor_bound {L : ℕ} (hL : 2≤L)
    {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n →
      eventMass (vectorMass (fun _ : Fin n => p))
        (SmallIntegerFactor (smallIntegerFactorCutoff n))≤9/(n:ℝ)^(1/10:ℝ) :=
  eventually_atTop.mp (positive_law_small_integer_factor_eventually hL hp hs)

/-- A bound valid in every positive degree, after absorbing finitely many
initial cases into a law-dependent constant. -/
theorem positive_law_small_integer_factor_power_bound {L : ℕ} (hL : 2≤L)
    {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) :
    ∃ K : ℝ, 0≤K ∧ ∀ n : ℕ, 1≤n →
      eventMass (vectorMass (fun _ : Fin n => p))
        (SmallIntegerFactor (smallIntegerFactorCutoff n))≤K/(n:ℝ)^(1/10:ℝ) := by
  obtain ⟨N,hN⟩ := positive_law_small_integer_factor_bound hL hp hs
  let f : ℕ → ℝ := fun n => eventMass (vectorMass (fun _ : Fin n => p))
    (SmallIntegerFactor (smallIntegerFactorCutoff n))
  have hf (n : ℕ) : 0≤f n :=
    eventMass_nonneg (vectorMass_nonneg (fun _ a => (hp a).le)) _
  let B : ℝ := ∑ i ∈ range N, f i*(i:ℝ)^(1/10:ℝ)
  have hB : 0≤B := sum_nonneg fun i _ =>
    mul_nonneg (hf i) (Real.rpow_nonneg (Nat.cast_nonneg i) _)
  refine ⟨9+B,by linarith,?_⟩
  intro n hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hx : (0:ℝ)<(n:ℝ)^(1/10:ℝ) := Real.rpow_pos_of_pos hnR _
  by_cases hlarge : N≤n
  · exact (hN n hlarge).trans (div_le_div_of_nonneg_right (by linarith) hx.le)
  · have hsingle : f n*(n:ℝ)^(1/10:ℝ)≤B :=
      single_le_sum (fun i _ => mul_nonneg (hf i)
        (Real.rpow_nonneg (Nat.cast_nonneg i) _)) (mem_range.mpr (by omega))
    apply (le_div_iff₀ hx).mpr
    change f n*(n:ℝ)^(1/10:ℝ)≤9+B
    linarith

/-- A power saving for the event of any nonconstant monic integer divisor
in the small range. This is the direct input to the complementary-degree sieve. -/
theorem positive_law_small_monic_divisor_power_bound {L : ℕ} (hL : 2≤L)
    {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) :
    ∃ K : ℝ, 0≤K ∧ ∀ n : ℕ, 1≤n →
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ f : ℤ[X], f.Monic ∧ 1≤f.natDegree ∧
          f.natDegree≤smallIntegerFactorCutoff n ∧
          f ∣ monicPolynomial (R := ℤ) a)≤K/(n:ℝ)^(1/10:ℝ) := by
  obtain ⟨K,hK,hbound⟩ := positive_law_small_integer_factor_power_bound hL hp hs
  refine ⟨K,hK,?_⟩
  intro n hn
  have he : (fun a : Fin n → Fin L => ∃ f : ℤ[X], f.Monic ∧ 1≤f.natDegree ∧
      f.natDegree≤smallIntegerFactorCutoff n ∧ f ∣ monicPolynomial (R := ℤ) a) =
      SmallIntegerFactor (smallIntegerFactorCutoff n) :=
    funext fun _ => propext smallIntegerFactor_iff_monic_divisor.symm
  rw [he]
  exact hbound n hn

end TaylorGalois.RandomPolynomial
