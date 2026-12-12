import TaylorGalois.PrescribeDiscriminant

/-!
# Local parametrizations and the distinguished branch
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset
open TaylorGalois.Hutchinson.Morse

variable {g h : ℂ[X]} {p m : ℕ} {b : Prop} [Decidable b]

theorem linearProduct_eval_zero {ι : Type*} {I : Finset ι} {x : ι → ℂ} {y : ℂ} :
    (linearProduct I x).eval y = 0 ↔ ∃ i ∈ I, x i = y := by
  classical
  simp only [linearProduct,eval_prod,prod_eq_zero_iff,eval_sub,eval_X,eval_C,sub_eq_zero]
  exact exists_congr fun i => and_congr_right fun _ => eq_comm

theorem local_roots (hg : g.Monic) (hd : 0 < g.natDegree) (hs : SimpleZeros g)
    (hh : h.eval 0 = 0) (hp : 0 < p) :
    ∃ u : ℂ → ℕ → ℂ, (∀ i ∈ g.roots.toFinset, Branch (u i)) ∧
      (∀ i ∈ g.roots.toFinset, Tendsto (u i) atTop (𝓝 i)) ∧
      (∀ᶠ k : ℕ in atTop, Set.InjOn (fun i => u i k) g.roots.toFinset ∧
        linearProduct g.roots.toFinset (fun i => u i k) = g - C (h.eval (-((k:ℂ)⁻¹^p))) ∧
        (h = g → u 0 k = -((k:ℂ)⁻¹^p))) := by
  classical
  have hf (i : ℂ) (hi : i ∈ g.roots.toFinset) :=
    local_branch (g := g) (i := i) (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi))
      (hs i (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi))) hh hp
  choose! f ha hf he hz using hf
  let u := fun i (k : ℕ) => f i ((k:ℂ)⁻¹)
  have hu (i : ℂ) (hi : i ∈ g.roots.toFinset) : Tendsto (u i) atTop (𝓝 i) := by
    have h := (ha i hi).continuousAt.tendsto.comp inv_nat_tendsto
    rw [hf i hi] at h
    exact h
  refine ⟨u,fun i hi => ⟨0,f i,ha i hi,by simp [u]⟩,hu,?_⟩
  have hin : ∀ᶠ k in atTop, ∀ i ∈ g.roots.toFinset, ∀ j ∈ g.roots.toFinset,
      u i k = u j k → i = j := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    filter_upwards [((hu i hi).sub (hu j hj)).eventually
      (eventually_ne_nhds (sub_ne_zero.mpr hij))] with k hk
    intro h
    exact (hk (by rw [h,sub_self])).elim
  have h₀ : ∀ᶠ k : ℕ in atTop, h = g → u 0 k = -((k:ℂ)⁻¹^p) := by
    by_cases h₀ : h = g
    · have h₀' : (0:ℂ) ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr
        ((mem_roots hg.ne_zero).mpr (by rw [← h₀];exact hh))
      exact (inv_nat_tendsto.eventually (hz 0 h₀' h₀ rfl)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (h₀ h).elim
  filter_upwards [hin,h₀,(eventually_all_finset g.roots.toFinset).mpr
    (fun i hi => inv_nat_tendsto.eventually (he i hi))] with k hk hk' hnew
  have hi : Set.InjOn (fun i => u i k) g.roots.toFinset := fun _ ha _ hb => hk _ ha _ hb
  refine ⟨hi,Eq.symm ?_,hk'⟩
  have hm : (g - C (h.eval (-((k:ℂ)⁻¹^p)))).Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one _ natDegree_sub_C.le
    rw [coeff_sub,coeff_C,if_neg hd.ne',sub_zero,coeff_natDegree,hg.leadingCoeff]
  apply partialProduct_eq (x:=u) hm (natDegree_sub_C.trans hs.card.symm) hi
  intro i hij
  rw [eval_sub,eval_C,sub_eq_zero]
  exact hnew i hij

theorem local_indices {u : ℂ → ℂ} (hs : SimpleZeros g) (hh : h.eval 0 = 0)
    (hpt : b → h = g) {z : ℂ} (hin : Set.InjOn u g.roots.toFinset)
    (he : linearProduct g.roots.toFinset u = g - C (h.eval z)) (hz : b → u 0 = z)
    (y : ℂ) :
    (∃ i ∈ indices g b, u i = y) ↔ g.eval y = h.eval z ∧ (b → y ≠ z) := by
  have hr : (∃ i ∈ g.roots.toFinset, u i = y) ↔ g.eval y = h.eval z := by
    rw [← linearProduct_eval_zero,he,eval_sub,eval_C,sub_eq_zero]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨hr.mp ⟨i,indices_subset hi,rfl⟩,fun hB h => ?_⟩
    have h₀ : (0:ℂ) ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr
      ((mem_roots hs.ne_zero).mpr (by rw [← hpt hB];exact hh))
    rw [indices,if_pos hB,mem_erase] at hi
    exact hi.1 (hin hi.2 h₀ (h.trans (hz hB).symm))
  · rintro ⟨hy,h₁⟩
    obtain ⟨i,hi,hiy⟩ := hr.mpr hy
    refine ⟨i,?_,hiy⟩
    rw [indices]
    split
    · next hb =>
        exact mem_erase.mpr ⟨by rintro rfl; exact h₁ hb (hiy.symm.trans (hz hb)),hi⟩
    · exact hi

private theorem linearProduct_scale (I : Finset ℂ) (u : ℂ → ℂ) (s : ℂ) :
    linearProduct I (fun i => s*u i) = (linearProduct I u).scaleRoots s := by
  induction I using Finset.induction_on with
  | empty => simp [linearProduct,one_scaleRoots]
  | @insert i I hi ih =>
    unfold linearProduct at ih ⊢
    rw [prod_insert hi,prod_insert hi,mul_scaleRoots_of_noZeroDivisors,X_sub_C_scaleRoots,
      mul_comm (u i),ih]

theorem integral_indices {k L : ℕ} (hk : 0 < k) {u : ℂ → ℂ} (hg : g.Monic)
    (hh : h.eval 0 = 0) (hpt : b → h = g ∧ m = p) (hb : m*g.natDegree = p*h.natDegree)
    (he : linearProduct g.roots.toFinset u = g - C (h.eval (-((k:ℂ)⁻¹^p))))
    (hz : b → u 0 = -((k:ℂ)⁻¹^p))
    (hi : IntegralCoeffs (scaled g h p m L k)) :
    IntegralCoeffs (linearProduct (indices g b) (fun i => (L:ℂ)*(k:ℂ)^m*u i)) := by
  have hkn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hh' : linearProduct (indices g b) (fun i => (L:ℂ)*(k:ℂ)^m*u i) * diagonal b (-(L:ℂ)) =
      scaled g h p m L k := by
    rw [scaled_eq hb hkn,← he,← linearProduct_scale]
    by_cases hB : b
    · have h₀ : (0:ℂ) ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr
        ((mem_roots hg.ne_zero).mpr (by rw [← (hpt hB).1];exact hh))
      have hu : (L:ℂ)*(k:ℂ)^m*u 0 = -L := by
        rw [hz hB,(hpt hB).2,inv_pow]
        field_simp
      rw [indices,if_pos hB,diagonal,if_pos hB,← hu,linearProduct,prod_erase_mul _ _ h₀]
      rfl
    · rw [indices,if_neg hB,diagonal,if_neg hB,mul_one]
  exact integral_of_mul (monic_prod_X_sub_C _ _) (diagonal_monic _ _)
    (by rw [← hh'] at hi;exact hi) (diagonal_integral b L)

end TaylorGalois.Prescription.Specialization
