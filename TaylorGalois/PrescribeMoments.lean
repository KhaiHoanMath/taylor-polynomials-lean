import TaylorGalois.PrescribeBranches
import Mathlib.Algebra.Squarefree.Basic

/-!
# Alternating moments and the Vandermonde

If a family of permutation orbits persists at many integer parameters,
its alternating moments M have both M² and MV integral, where V is the
Vandermonde. The finite-difference lemma makes these polynomial.
When V² is squarefree in the parameter, M/V must be polynomial. This
forces each moment growing more slowly than V to vanish.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset Equiv

theorem Branch.prod {ι : Type*} (I : Finset ι) (x : ι → ℕ → ℂ)
    (h : ∀ i ∈ I, Branch (x i)) : Branch (fun k => ∏ i ∈ I, x i k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [prod_empty] using Branch.const 1
  | @insert i I hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Branch.sub {f g : ℕ → ℂ} (hf : Branch f) (hg : Branch g) :
    Branch (fun k => f k - g k) := by
  simpa only [mul_neg_one,sub_eq_add_neg] using hf.add (hg.mul (Branch.const (-1)))

private theorem polynomial_limit_zero {P : ℂ[X]}
    (h : Tendsto (fun k : ℕ => P.eval (k:ℂ)) atTop (𝓝 0)) : P = 0 := by
  have ht := ((poly_analytic P.reverse 0).continuousAt.tendsto.comp inv_nat_tendsto)
  rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse] at ht
  have hh : Tendsto (fun k : ℕ => P.eval (k:ℂ) * ((k:ℂ)⁻¹)^P.natDegree) atTop (𝓝 0) := by
    simpa only [zero_mul] using h.mul (inv_nat_tendsto.pow P.natDegree)
  have he : (fun k : ℕ => P.eval (k:ℂ) * ((k:ℂ)⁻¹)^P.natDegree) =ᶠ[atTop]
      fun k => P.reverse.eval ((k:ℂ)⁻¹) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    let : Invertible (k:ℂ) := invertibleOfNonzero hn
    have h' := eval₂_reverse_mul_pow (RingHom.id ℂ) (k:ℂ) P
    rw [invOf_eq_inv,eval₂_id,eval₂_id] at h'
    rw [← h',inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ hn)]
  exact leadingCoeff_eq_zero.mp (tendsto_nhds_unique ht (hh.congr' he))

/-- Alternating moments of order below the Vandermonde vanish. -/
theorem moment_vanish {M V : ℕ → ℂ} (hm : Branch M) (hv : Branch V)
    {D : ℂ[X]} (hd : Squarefree D) (hd' : ∀ᶠ k : ℕ in atTop, V k ^ 2 = D.eval (k:ℂ))
    (hn : ∀ᶠ k in atTop, V k ≠ 0)
    {s : ℕ → Prop} (hs : ¬ Sparse s)
    (hi : ∀ᶠ k in atTop, s k → (∃ a : ℤ, M k * V k = a) ∧ (∃ b : ℤ, M k * M k = b))
    (ht : Tendsto (fun k => M k / V k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, M k = 0 := by
  obtain ⟨A,ha⟩ := (hm.mul hv).polynomial hs (hi.mono fun _ hk h => (hk h).1)
  obtain ⟨B,hb⟩ := (hm.mul hm).polynomial hs (hi.mono fun _ hk h => (hk h).2)
  have he : A^2 = D * B := by
    apply polynomial_eq_of_frequent
    apply Eventually.frequently
    filter_upwards [ha,hb,hd'] with k ha hb hd
    rw [eval_pow,eval_mul,← ha,← hb,← hd]
    ring
  obtain ⟨Q,hq⟩ := hd.isRadical 2 A ⟨B,he⟩
  have ht' : Tendsto (fun k : ℕ => Q.eval (k:ℂ)) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [ha,hd',hn] with k ha hd hn
    rw [hq,eval_mul,← hd] at ha
    rw [div_eq_iff hn]
    apply mul_right_cancel₀ hn
    rw [ha]
    ring
  have hz := polynomial_limit_zero ht'
  filter_upwards [ha,hn] with k ha hn
  rw [hq,hz,mul_zero,eval_zero] at ha
  exact (mul_eq_zero.mp ha).resolve_right hn

variable {ι : Type*} {x : ι → ℕ → ℂ} {J E : Finset (ι × ι)} {G : Finset (Perm ι)}
  {e : Perm ι → ℂ}

def vand (J : Finset (ι × ι)) (x : ι → ℕ → ℂ) (k : ℕ) :=
  ∏ a ∈ J, (x a.1 k - x a.2 k)

def moment (G : Finset (Perm ι)) (e : Perm ι → ℂ) (x : ι → ℕ → ℂ)
    (E : Finset (ι × ι)) (k : ℕ) :=
  ∑ σ ∈ G, e σ * ∏ a ∈ E, x (σ a.1) k

theorem moment_branch (hx : ∀ i, Branch (x i)) :
    Branch (moment G e x E) :=
  Branch.sum G (fun σ k => e σ * ∏ a ∈ E, x (σ a.1) k)
    (fun σ _ => (Branch.const _).mul
      (Branch.prod E (fun a k => x (σ a.1) k) (fun _ _ => hx _)))

theorem vand_branch (hx : ∀ i, Branch (x i)) : Branch (vand J x) :=
  Branch.prod J (fun a k => x a.1 k - x a.2 k) (fun _ _ => (hx _).sub (hx _))

/-- The interpolation product has only its identity term left when
every nonidentity permutation uses at least one of the directed edges. -/
theorem moment_obstruction [DecidableEq ι] (hG : (1 : Perm ι) ∈ G) (he : e 1 ≠ 0)
    (hE : ∀ σ ∈ G, σ ≠ 1 → ∃ a ∈ E, σ a.1 = a.2)
    {k : ℕ} (hx : ∀ a ∈ E, x a.1 k ≠ x a.2 k)
    (hz : ∀ K ⊆ E, moment G e x K k = 0) : False := by
  classical
  let f (σ : Perm ι) := e σ * ∏ a ∈ E, (x (σ a.1) k - x a.2 k)
  have hn : ∑ σ ∈ G, f σ ≠ 0 := by
    rw [sum_eq_single_of_mem 1 hG]
    · exact mul_ne_zero he (prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (hx a ha))
    · intro σ hσ hn
      obtain ⟨a,ha,h⟩ := hE σ hσ hn
      exact mul_eq_zero_of_right _ (prod_eq_zero ha (by rw [h,sub_self]))
  apply hn
  unfold f
  have hh (σ : Perm ι) := Finset.prod_sub (fun a : ι × ι => x (σ a.1) k) (fun a => x a.2 k) E
  simp only [hh,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun K hK => ?_
  have h := hz (E \ K) sdiff_subset
  calc
    _ = moment G e x (E \ K) k * (-1)^K.card * ∏ a ∈ K, x a.2 k := by
      unfold moment
      rw [sum_mul,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h,zero_mul,zero_mul]

end TaylorGalois.Prescription.Specialization
