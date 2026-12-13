import TaylorGalois.FactorialAlternating
import TaylorGalois.PrimeSupplyAP
import TaylorGalois.TwoMeans

/-!
# Eventual irreducibility and vanishing other frequency

For every fixed positive factorial exponent, primes in a proportional
interval exclude every proper factor. The statement is uniform in all
choices of the signs, including a different choice at each degree.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Filter Topology Central Frequency
open scoped Classical

variable {k n : ℕ}

/-- A prime can eventually be chosen so close to the degree that the
complementary degree is smaller than the global factor obstruction. -/
theorem eventually_factor_prime (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ≤ n ∧ n < 2*p ∧
      n-p < n/n.gcd k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let t : ℝ := (2*k-1)/(2*k)
  let u : ℝ := (4*k-1)/(4*k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < t := by dsimp [t]; exact div_pos (by linarith) (by positivity)
  have htu : t < u := by dsimp [t,u]; field_simp; linarith
  obtain ⟨δ,hδ,hS⟩ := PrimeSupply.eventually_primes_product (1 : ZMod 1)
    isUnit_one ht htu
  filter_upwards [hS,eventually_ge_atTop (2*k)] with n hn hnk
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  obtain ⟨S,hp,hs⟩ := hn
  have hne : S.Nonempty := by
    by_contra! hz
    rw [hz,prod_empty,Real.log_one] at hs
    exact hs.not_ge (by positivity)
  obtain ⟨p,hp'⟩ := hne
  obtain ⟨hpr,hl,hu,_⟩ := hp p hp'
  dsimp only [t] at hl
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hl
  dsimp only [u] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hu
  have hpn : p < n := by
    have h : (p : ℝ) < n := by nlinarith
    exact_mod_cast h
  have hnp : n < 2*p := by
    have h : (n : ℝ) < 2*p := by nlinarith
    exact_mod_cast h
  refine ⟨p,hpr,by omega,hpn.le,hnp,?_⟩
  have hgap : k*(n-p) < n := by
    have hsub : ((n-p : ℕ) : ℝ) = n-p := Nat.cast_sub hpn.le
    have h : (k : ℝ)*(n-p) < n := by nlinarith
    exact_mod_cast (show (k : ℝ)*(n-p : ℕ) < n by rw [hsub]; exact h)
  have hg : n.gcd k ≤ k := Nat.gcd_le_right n hk
  have he : n.gcd k*(n/n.gcd k)=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  by_contra h
  have hh : n/n.gcd k ≤ n-p := by omega
  have h₁ := Nat.mul_le_mul_left (n.gcd k) hh
  have h₂ := Nat.mul_le_mul_right (n-p) hg
  omega

/-- Every sufficiently high section is irreducible, uniformly in its signs. -/
theorem eventually_irreducible (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ ε : ℕ → ℚ, Signs ε → Irreducible (sectionPoly k n ε) := by
  filter_upwards [eventually_factor_prime hk] with n hn ε hε
  obtain ⟨p,hp,hkp,hl,hu,hgap⟩ := hn
  exact irreducible_of_prime hε hk hp hkp hl hu hgap

/-- Over each fixed number field every sufficiently high section has Galois
image containing the alternating group, uniformly in the sign choices. -/
theorem eventually_alternating (F : Type*) [Field F] [NumberField F]
    (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ ε : ℕ → ℚ, Signs ε →
      Irreducible (sectionPoly k n ε) ∧
      alt ((sectionPoly k n ε).map (algebraMap ℚ F)) ≤
        image ((sectionPoly k n ε).map (algebraMap ℚ F)) := by
  filter_upwards [eventually_irreducible hk,eventually_ge_atTop 50,
    eventually_ge_atTop (2*k),eventually_ge_atTop (baseBound F)] with n hi hn hk' hF ε hε
  exact ⟨hi ε hε,alternating_field F hε hk hn hk' hF (hi ε hε)⟩

/-- The third group label occurs only finitely often, even when the signs
are allowed to vary between rows. -/
theorem eventually_not_other (F : Type*) [Field F] [NumberField F]
    (hk : 0 < k) (ε : ℕ → ℕ → ℚ) (hε : ∀ n, Signs (ε n)) :
    ∀ᶠ n : ℕ in atTop, n ∉ Means.O (fun n =>
      (sectionPoly k n (ε n)).map (algebraMap ℚ F)) := by
  filter_upwards [eventually_alternating F hk,eventually_ge_atTop 1] with n hn hn1
  obtain ⟨hi,ha⟩ := hn (ε n) (hε n)
  let f := (sectionPoly k n (ε n)).map (algebraMap ℚ F)
  have hs : f.Separable := hi.separable.map
  have hd : 0 < f.natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective,sectionPoly_degree (hε n)]
    omega
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have H := Sign.galois_image_of_alternating_containment (E := f.SplittingField) f hs hd ha
  change ¬¬(Means.symmetric f ∨ Means.alternating f)
  apply not_not.mpr
  by_cases he : IsSquare f.discr
  · exact Or.inr ⟨hs,H.1 he⟩
  · exact Or.inl ⟨hs,H.2 he⟩

/-- The factorial-power family has limiting other frequency zero over
every number field. This holds uniformly for a triangular array of signs. -/
theorem other_frequency_zero (F : Type*) [Field F] [NumberField F]
    (hk : 0 < k) (ε : ℕ → ℕ → ℚ) (hε : ∀ n, Signs (ε n)) :
    Tendsto (freq (Means.O (fun n =>
      (sectionPoly k n (ε n)).map (algebraMap ℚ F)))) atTop (𝓝 0) := by
  have H := tendsto_freq_sub_of_eventuallyEq (T := ∅) (show
      ∀ᶠ n : ℕ in atTop, n ∈ Means.O (fun n =>
        (sectionPoly k n (ε n)).map (algebraMap ℚ F)) ↔ n ∈ (∅ : Set ℕ) by
    filter_upwards [eventually_not_other F hk ε hε] with n hn
    simp [hn])
  have hz : freq (∅ : Set ℕ) = fun _ => (0 : ℝ) := by
    funext N
    simp [freq,mean,digit]
  simpa only [hz,sub_zero] using H

end TaylorGalois.Factorial
