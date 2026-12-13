import TaylorGalois.TailDyadicCoefficients
import TaylorGalois.TailNewtonRootCount
import TaylorGalois.TailNewtonPerturbation
import TaylorGalois.TailLocalOrder

/-! # The dyadic edge and its exact root count -/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Polynomial IsDedekindDomain Reciprocal Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem dyadic_weightInterval_of_coefficients (P : HeightOneSpectrum (𝓞 K))
    (hP : (2 : 𝓞 K)∈P.asIdeal) {f : ℤ[X]} {d : ℕ} (hd : 0<d)
    (hl : ∃z : ℤ,f.coeff (d-1)=4*z+2) (hr : Odd (f.coeff (2*d-1)))
    (hlo : ∀j<d-1,(4 : ℤ)∣f.coeff j)
    (hmi : ∀j<2*d-1,(2 : ℤ)∣f.coeff j) :
    let v := orderOfValuation (P.valuation K)
    WeightInterval v (a := d) (b := v.val (2 : K))
      (f.map (algebraMap ℤ K)) (d-1) (2*d-1) ((2*d-1 : ℕ)*v.val (2 : K)) := by
  let v := orderOfValuation (P.valuation K)
  let e := v.val (2 : K)
  have he : 0<e := order_p_pos P Nat.prime_two (nat_mem_place_iff Nat.prime_two P hP)
  have hd' : (0 : ℤ)<d := by exact_mod_cast hd
  have hdc : ((d-1 : ℕ) : ℤ)=(d : ℤ)-1 := by omega
  have hrc : ((2*d-1 : ℕ) : ℤ)=2*(d : ℤ)-1 := by omega
  obtain ⟨z,hz⟩ := hl
  have hl0 : f.coeff (d-1)≠0 := by rw [hz];omega
  have hr0 : f.coeff (2*d-1)≠0 := by obtain ⟨z,hz⟩ := hr;rw [hz];omega
  have hvl : v.val ((f.coeff (d-1) : ℤ) : K)=e := by
    rw [hz]
    exact order_int_four_add_two P hP z
  have hvr : v.val ((f.coeff (2*d-1) : ℤ) : K)=0 := order_int_odd P hP hr
  have hv0 (j : ℕ) (hj : f.coeff j≠0) : 0≤v.val ((f.coeff j : ℤ) : K) :=
    v.int_integral _ (by exact_mod_cast hj)
  have hvlo (j : ℕ) (hj : j<d-1) (hn : f.coeff j≠0) :
      2*e≤v.val ((f.coeff j : ℤ) : K) := by
    exact order_int_dvd_lower P (r := 2) hn (by norm_num;exact hlo j hj)
  have hvmi (j : ℕ) (hj : j<2*d-1) (hn : f.coeff j≠0) :
      e≤v.val ((f.coeff j : ℤ) : K) := by
    simpa using order_int_dvd_lower P (r := 1) hn (by simpa using hmi j hj)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [coeff_map,eq_intCast]
    exact_mod_cast hl0
  · rw [coeff_map,eq_intCast]
    exact_mod_cast hr0
  · unfold coefficientWeight
    rw [coeff_map,eq_intCast,hvl,hdc,hrc]
    ring
  · unfold coefficientWeight
    rw [coeff_map,eq_intCast,hvr]
    ring
  · intro j hj
    rw [coeff_map,eq_intCast] at hj
    have hj0 : f.coeff j≠0 := by exact_mod_cast hj
    unfold coefficientWeight
    rw [coeff_map,eq_intCast]
    change ((2*d-1 : ℕ) : ℤ)*e≤(d : ℤ)*v.val ((f.coeff j : ℤ) : K)+e*j
    rw [hrc]
    by_cases hlo' : j<d-1
    · have hh := hvlo j hlo' hj0
      have hj' : (0 : ℤ)≤j := by positivity
      nlinarith
    by_cases hmi' : j<2*d-1
    · have hh := hvmi j hmi' hj0
      have hj' : (d : ℤ)-1≤j := by omega
      nlinarith
    · have hh := hv0 j hj0
      have hj' : 2*(d : ℤ)-1≤j := by omega
      nlinarith
  · intro j hio hj
    rw [coeff_map,eq_intCast] at hj
    have hj0 : f.coeff j≠0 := by exact_mod_cast hj
    unfold coefficientWeight
    rw [coeff_map,eq_intCast]
    change ((2*d-1 : ℕ) : ℤ)*e<(d : ℤ)*v.val ((f.coeff j : ℤ) : K)+e*j
    rw [hrc]
    rcases hio with hjl|hjr
    · have hh := hvlo j hjl hj0
      have hj' : (0 : ℤ)≤j := by positivity
      nlinarith
    · have hh := hv0 j hj0
      have hj' : 2*(d : ℤ)-1<j := by omega
      nlinarith

theorem positive_three_power_two_weightInterval {t n : ℕ} (hn : 2^(t+1)≤n)
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K)∈P.asIdeal) :
    let v := orderOfValuation (P.valuation K)
    WeightInterval v (a := (2^t : ℕ)) (b := v.val (2 : K))
      (((integral 3 (2^(t+1)) n).reverse.comp (X+1)).map (algebraMap ℤ K))
      (2^t-1) (2^(t+1)-1) ((2^(t+1)-1 : ℕ)*v.val (2 : K)) := by
  obtain ⟨hl,hr,hlo,hmi⟩ := positive_three_power_two_edge_coefficients hn
  have hk : 2^(t+1)=2*2^t := by rw [pow_succ];omega
  rw [hk] at hl hr hlo hmi ⊢
  exact dyadic_weightInterval_of_coefficients P hP (by positivity) hl hr hlo hmi

end TaylorGalois.Tail
