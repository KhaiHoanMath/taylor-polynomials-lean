import TaylorGalois.PrescribeRows

/-!
# Squarefree factors from simple branch points

For a critical point y of g the corresponding factor in the
discriminant is g(y) − h(Z). On the diagonal divide this by
(Z − y)². The remaining roots are simple. Pulling back by
Z = −1/T^p preserves simplicity away from zero, and reversal
shows the cleared polynomial has no root at zero.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset
open TaylorGalois.Hutchinson.Morse

variable {g h : ℂ[X]} {p : ℕ} {b : Prop} [Decidable b]

theorem SimpleZeros.ne_zero (hs : SimpleZeros g) : g ≠ 0 := by
  rintro rfl
  exact hs 0 (by simp) (by simp)

theorem SimpleZeros.squarefree (hs : SimpleZeros g) : Squarefree g := by
  intro q hq
  by_contra hn
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root q (mt isUnit_iff_degree_eq_zero.mpr hn)
  obtain ⟨R,rfl⟩ := hq
  rw [IsRoot.def] at hz
  exact hs z (by simp [hz]) (by simp [derivative_mul,hz])

theorem SimpleZeros.mul (hg : SimpleZeros g) (hh : SimpleZeros h)
    (hdis : ∀ z, g.eval z = 0 → h.eval z ≠ 0) : SimpleZeros (g*h) := by
  intro z hz
  rw [eval_mul,mul_eq_zero] at hz
  rw [derivative_mul,eval_add,eval_mul,eval_mul]
  rcases hz with h|h
  · rw [h,zero_mul,add_zero]
    exact mul_ne_zero (hg z h) (hdis z h)
  · rw [h,mul_zero,zero_add]
    exact mul_ne_zero (fun e => hdis z e h) (hh z h)

theorem SimpleZeros.const {c : ℂ} (hc : c ≠ 0) : SimpleZeros (C c) :=
  fun z h => (hc ((eval_C (x:=z)).symm.trans h)).elim

theorem SimpleZeros.prod {ι : Type*} (I : Finset ι) (f : ι → ℂ[X])
    (hs : ∀ i ∈ I, SimpleZeros (f i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ z, (f i).eval z = 0 → (f j).eval z ≠ 0) :
    SimpleZeros (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using SimpleZeros.const (one_ne_zero : (1:ℂ) ≠ 0)
  | @insert i I hi ih =>
    have hI := insert_subset_iff.mp (Subset.refl (insert i I))
    rw [prod_insert hi]
    refine (hs i hI.1).mul (ih (fun j hj => hs j (hI.2 hj))
      (fun j hj k hk => hd j (hI.2 hj) k (hI.2 hk))) ?_
    intro z hz
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun j hj => hd i hI.1 j (hI.2 hj)
      (by rintro rfl;exact hi hj) z hz

def pullback (P : ℂ[X]) (p : ℕ) : ℂ[X] :=
  C ((-1:ℂ)^P.natDegree) * P.reverse.comp (-(X^p))

theorem pullback_eval (P : ℂ[X]) {t : ℂ} (ht : t ≠ 0) (p : ℕ) :
    (pullback P p).eval t = t^(p*P.natDegree) * P.eval (-(t⁻¹^p)) := by
  have hn : -(t⁻¹^p) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ht))
  let : Invertible (-(t⁻¹^p)) := invertibleOfNonzero hn
  have he := eval₂_reverse_mul_pow (RingHom.id ℂ) (-(t⁻¹^p)) P
  rw [invOf_eq_inv,inv_neg,← inv_pow,inv_inv,eval₂_id,eval₂_id] at he
  rw [pullback,eval_mul,eval_C,eval_comp,eval_neg,eval_pow,eval_X,← he,
    ← neg_one_mul (t⁻¹^p),mul_pow,← pow_mul t⁻¹,inv_pow]
  field_simp

theorem pullback_nonzero (hg : g ≠ 0) (hp : 0 < p) :
    (pullback g p).eval 0 ≠ 0 := by
  rw [pullback,eval_mul,eval_C,eval_comp,eval_neg,eval_pow,eval_X,zero_pow hp.ne',
    neg_zero,← coeff_zero_eq_eval_zero,coeff_zero_reverse]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (leadingCoeff_ne_zero.mpr hg)

theorem SimpleZeros.pull (hg : SimpleZeros g) (hp : 0 < p) : SimpleZeros (pullback g p) := by
  intro t h
  have ht : t ≠ 0 := fun e => pullback_nonzero hg.ne_zero hp (e ▸ h)
  rw [pullback_eval _ ht] at h
  have hz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)
  have he : (fun u : ℂ => (pullback g p).eval u) =ᶠ[𝓝 t]
      (fun u => u^(p*g.natDegree) * g.eval (-(u⁻¹^p))) := by
    filter_upwards [eventually_ne_nhds ht] with u hu
    exact pullback_eval _ hu _
  have hq := (((hasDerivAt_id' t).inv ht).pow p).neg
  have hr := ((hasDerivAt_id' t).pow (p*g.natDegree)).mul ((g.hasDerivAt _).comp t hq)
  have hd := (hr.congr_of_eventuallyEq he).unique ((pullback g p).hasDerivAt t)
  simp only [Pi.pow_apply,Pi.neg_apply,Pi.inv_apply,Function.comp_apply,hz,mul_zero,zero_add] at hd
  rw [← hd]
  have hpn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact mul_ne_zero (pow_ne_zero _ ht) (mul_ne_zero (hg _ hz)
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hpn (pow_ne_zero _ (inv_ne_zero ht)))
      (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ ht)))))

theorem reduced_critical (hh : 0 < h.natDegree) (hc : CriticalSeparation g h b)
    (hpt : b → h = g) (y : ℂ) (hy : g.derivative.eval y = 0) :
    ∃ Q : ℂ[X], SimpleZeros Q ∧ Q.natDegree = h.natDegree - (if b then 2 else 0) ∧
      (diagonal b y)^2 * Q = C (g.eval y) - h := by
  let P := C (g.eval y) - h
  have hd : P.natDegree = h.natDegree := by
    rw [show P = -(h - C (g.eval y)) by simp [P],natDegree_neg,natDegree_sub_C]
  have hn := ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have hroot (z : ℂ) (h₀ : P.eval z = 0) (h₁ : P.derivative.eval z = 0) :
      b ∧ z = y ∧ P.derivative.derivative.eval z ≠ 0 := by
    simp only [P,eval_sub,eval_C,sub_eq_zero] at h₀
    simp only [P,derivative_sub,derivative_C,zero_sub,map_neg,eval_neg,neg_eq_zero] at h₁ ⊢
    obtain ⟨hB,he,hne⟩ := hc y z h₀ hy h₁
    exact ⟨hB,he.symm,by rw [hpt hB,← he]; exact neg_ne_zero.mpr hne⟩
  by_cases hB : b
  · have he : P.IsRoot y := by simp [P,IsRoot.def,hpt hB]
    have he' : P.derivative.IsRoot y := by simp [P,IsRoot.def,hpt hB,hy]
    have hmul := (one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨he,he'⟩
    have hdiv := (pow_dvd_pow (X-C y) (show 2 ≤ P.rootMultiplicity y from hmul)).trans
      (pow_rootMultiplicity_dvd P y)
    obtain ⟨Q,hQ⟩ := hdiv
    refine ⟨Q,?_,?_,by rw [diagonal,if_pos hB];exact hQ.symm⟩
    · intro z hz hdz
      have h₀ : P.eval z = 0 := by rw [hQ,eval_mul,hz,mul_zero]
      have h₁ : P.derivative.eval z = 0 := by
        rw [hQ,derivative_mul,eval_add,eval_mul,eval_mul,hz,hdz,mul_zero,mul_zero,zero_add]
      obtain ⟨_,rfl,hne⟩ := hroot z h₀ h₁
      apply hne
      rw [hQ,sq]
      simp only [derivative_mul,derivative_add,eval_add,eval_mul,eval_sub,eval_X,eval_C,
        sub_self,hz,mul_zero,zero_mul,add_zero]
    · have hn' : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hn)
      rw [hQ,natDegree_mul (pow_ne_zero _ (monic_X_sub_C y).ne_zero) hn',
        natDegree_pow,natDegree_X_sub_C] at hd
      rw [if_pos hB]
      omega
  · exact ⟨P,fun z hz hd => hB (hroot z hz hd).1,by simp [hd,hB],
      by simp [diagonal,hB,P]⟩

end TaylorGalois.Prescription.Specialization
