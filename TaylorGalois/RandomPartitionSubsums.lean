import TaylorGalois.RandomSingleFactorConcentration
import TaylorGalois.RandomFactorPartition

/-!
# A closed probability bound for subsums of the actual factor partition

Every submultiset of factor degrees is realized by the product of the
corresponding normalized irreducible factors, including multiplicities.
The one-field sieve therefore supplies condition (b) of BSK Proposition
12.1 with δ=1/500000 and an explicit absolute coefficient.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid Filter
open scoped BigOperators Classical Topology

private theorem submultiset_map_lift {α β : Type*} (f : α → β)
    {u : Multiset β} {b : Multiset α} (hu : u ≤ b.map f) :
    ∃ v : Multiset α, v ≤ b ∧ v.map f = u := by
  induction u using Multiset.induction_on generalizing b with
  | empty => exact ⟨0, Multiset.zero_le _, by simp⟩
  | @cons a u ih =>
    have ha : a ∈ b.map f := Multiset.mem_of_le hu (Multiset.mem_cons_self _ _)
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
    have hur : u ≤ (b.erase x).map f := by
      rw [Multiset.map_erase_of_mem f b hx]
      simpa only [Multiset.erase_cons_head] using Multiset.erase_le_erase (f x) hu
    obtain ⟨v,hv,he⟩ := ih hur
    refine ⟨x ::ₘ v, ?_, by simp only [Multiset.map_cons, he]⟩
    exact (Multiset.cons_le_cons x hv).trans_eq (Multiset.cons_erase hx)

theorem exists_monic_divisor_of_factorPartition_subsum {q : ℕ} [Fact q.Prime]
    {f : (ZMod q)[X]} (hf : f.Monic) {u : Multiset ℕ} (hu : u ≤ factorPartition f) :
    ∃ g : MonicDegree (ZMod q) u.sum, g.val ∣ f := by
  obtain ⟨v,hv,he⟩ := submultiset_map_lift Polynomial.natDegree hu
  have hmonic : ∀ P ∈ v, P.Monic := by
    intro P hP
    exact ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
      (Multiset.mem_of_le hv hP)).2.1
  have hm : v.prod.Monic := by
    simpa only [Multiset.map_id] using Polynomial.monic_multiset_prod_of_monic v id hmonic
  have hdeg : v.prod.natDegree = u.sum := by
    rw [Polynomial.natDegree_multiset_prod_of_monic v hmonic, he]
  refine ⟨⟨v.prod,hm,hdeg⟩, ?_⟩
  have hd := Multiset.prod_dvd_prod_of_le hv
  simpa only [prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self] using hd

/-- The actual factor partition has the single-partition subsum estimate
required by BSK12.1(b), with one onset for every coordinate and degree. -/
theorem positive_law_fourPrime_partition_subsum_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (n : ℝ)^(1-(1/500000 : ℝ)/2) ≤ k → k ≤ n/2 → ∀ i : Fin 4,
        eventMass (vectorMass (fun _ : Fin n => p))
          (fun a => ∃ u : Multiset ℕ,
            u ≤ factorPartition (monicPolynomial (R := ZMod (q i)) a) ∧ u.sum = k) ≤
          singleFactorConstant smoothDegreeConstant * (k : ℝ)^(-1/500000 : ℝ) := by
  filter_upwards [positive_law_single_factor_degree_bound q hc hprod hL hp hs h,
    eventually_ge_atTop 2] with n hn hn2 k hk hkn i
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
  have hk' : ⌊(n : ℝ)^(1/10 : ℝ)⌋₊+1 ≤ k := by
    apply Nat.succ_le_iff.mpr
    apply (Nat.floor_lt (by positivity)).mpr
    exact (Real.rpow_lt_rpow_of_exponent_lt hn1
      (by norm_num : (1/10 : ℝ) < 1-(1/500000 : ℝ)/2)).trans_le hk
  have hcover : eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ u : Multiset ℕ,
        u ≤ factorPartition (monicPolynomial (R := ZMod (q i)) a) ∧ u.sum = k) ≤
      eventMass (vectorMass (fun _ : Fin n => p))
        (jointFactorDegreeEvent (fun _ : Unit => q i) k) := by
    apply eventMass_mono (vectorMass_nonneg (fun _ a => (hp a).le))
    rintro a ⟨u,hu,he⟩ _
    obtain ⟨g,hg⟩ := exists_monic_divisor_of_factorPartition_subsum (monicPolynomial_monic a) hu
    exact ⟨⟨g.val,g.property.1,g.property.2.trans he⟩,hg⟩
  apply (hcover.trans (hn k hk' hkn i)).trans
  apply mul_le_mul_of_nonneg_left _
    (singleFactorConstant_nonneg (show 0 ≤ smoothDegreeConstant by
      unfold smoothDegreeConstant; positivity))
  exact Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k)
    (by exact_mod_cast hkn.trans (Nat.div_le_self n 2)) (by norm_num)

end TaylorGalois.RandomPolynomial
