import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Integral values of analytic branches at infinity

An elementary specialization argument for §2. A function meromorphic
at infinity which takes integer values on a piecewise syndetic set of
positive integers agrees with a polynomial near infinity. The proof
takes finite differences on a sequence of sets with bounded gaps on
long intervals. No quantitative form of Hilbert irreducibility is used.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset

/-- The complement of a piecewise syndetic set contains stretches of
any prescribed length within uniformly bounded distance. -/
def Sparse (s : ℕ → Prop) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ k : ℕ, ∃ a : ℕ, k ≤ a ∧ a ≤ k + m ∧
    ∀ i, a ≤ i → i ≤ a + n → ¬s i

variable {s t : ℕ → Prop}

theorem Sparse.mono (ht : Sparse t) (hst : ∀ i, s i → t i) : Sparse s := by
  intro n
  obtain ⟨m,h⟩ := ht n
  refine ⟨m,fun k => ?_⟩
  obtain ⟨a,ha,hb,hc⟩ := h k
  exact ⟨a,ha,hb,fun i hi hj h' => hc i hi hj (hst i h')⟩

theorem Sparse.union (hs : Sparse s) (ht : Sparse t) :
    Sparse (fun i => s i ∨ t i) := by
  intro n
  obtain ⟨l,h⟩ := hs n
  obtain ⟨m,h'⟩ := ht (l+n)
  refine ⟨m+l,fun k => ?_⟩
  obtain ⟨a,ha,hb,hc⟩ := h' k
  obtain ⟨b,hd,he,hf⟩ := h a
  exact ⟨b,by omega,by omega,fun i hi hj => not_or.mpr
    ⟨hf i hi hj,hc i (by omega) (by omega)⟩⟩

theorem sparse_of_eventually (h : ∀ᶠ k in atTop, ¬s k) : Sparse s := by
  obtain ⟨m,hm⟩ := h.exists_forall_of_atTop
  exact fun _ => ⟨m, fun k => ⟨k+m,by omega,le_rfl,fun i hi _ => hm i (by omega)⟩⟩

theorem sparse_union {ι : Type*} (I : Finset ι) (s : ι → ℕ → Prop)
    (hs : ∀ i ∈ I, Sparse (s i)) : Sparse (fun k => ∃ i ∈ I, s i k) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact sparse_of_eventually (by simp)
  | @insert i I _ ih =>
    have h := (hs i (mem_insert_self ..)).union
      (ih (fun j hj => hs j (mem_insert_of_mem hj)))
    refine h.mono ?_
    rintro k ⟨j,hj,hk⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact Or.inl hk
    · exact Or.inr ⟨j,hj,hk⟩

/-- One nonzero shift retains piecewise syndeticity in the intersection. -/
theorem shift_overlap (hs : ¬Sparse s) :
    ∃ h : ℕ, 0 < h ∧ ¬Sparse (fun k => s k ∧ s (k+h)) := by
  by_contra! hc
  apply hs
  intro n
  have hbad := sparse_union (Icc 1 (2*n+1)) (fun h k => s k ∧ s (k+h))
    (fun h hh => hc h (mem_Icc.mp hh).1)
  obtain ⟨m,hm⟩ := hbad n
  refine ⟨m+n+1,fun k => ?_⟩
  obtain ⟨a,ha,hb,he⟩ := hm k
  by_cases h : ∀ i, a ≤ i → i ≤ a+n → ¬s i
  · exact ⟨a,ha,by omega,h⟩
  push Not at h
  obtain ⟨i,hi,hj,hsi⟩ := h
  refine ⟨a+n+1,by omega,by omega,fun j h₁ h₂ hsj => ?_⟩
  exact he i hi hj ⟨j-i,mem_Icc.mpr ⟨by omega,by omega⟩,hsi,by rwa [Nat.add_sub_of_le (by omega : i ≤ j)]⟩

theorem frequent_of_not_sparse (hs : ¬Sparse s) : ∃ᶠ k in atTop, s k :=
  fun h => hs (sparse_of_eventually h)

theorem inv_nat_tendsto : Tendsto (fun k : ℕ => (k : ℂ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded

/-- A branch meromorphic at infinity with at most a pole there. -/
def Branch (f : ℕ → ℂ) : Prop :=
  ∃ (m : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧
    ∀ᶠ k in atTop, f k = (k : ℂ)^m * g ((k:ℂ)⁻¹)

variable {f g : ℕ → ℂ}

theorem Branch.const (c : ℂ) : Branch (fun _ => c) :=
  ⟨0,fun _ => c,analyticAt_const,by simp⟩

theorem Branch.mul (hf : Branch f) (hg : Branch g) : Branch (fun k => f k * g k) := by
  obtain ⟨m,a,ha,h₁⟩ := hf
  obtain ⟨n,b,hb,h₂⟩ := hg
  refine ⟨m+n,fun x => a x * b x,ha.mul hb,?_⟩
  filter_upwards [h₁,h₂] with k hk hk'
  rw [hk,hk',pow_add]
  ring

theorem Branch.add (hf : Branch f) (hg : Branch g) : Branch (fun k => f k + g k) := by
  obtain ⟨m,a,ha,h₁⟩ := hf
  obtain ⟨n,b,hb,h₂⟩ := hg
  refine ⟨m+n,fun x => x^n*a x + x^m*b x,
    ((analyticAt_id.pow _).mul ha).add ((analyticAt_id.pow _).mul hb),?_⟩
  filter_upwards [h₁,h₂,eventually_gt_atTop 0] with k hk hk' hk''
  have hne : (k:ℂ) ≠ 0 := by exact_mod_cast hk''.ne'
  rw [hk,hk',pow_add,inv_pow,inv_pow]
  field_simp

theorem Branch.sum {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℂ)
    (h : ∀ i ∈ I, Branch (f i)) : Branch (fun k => ∑ i ∈ I, f i k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using Branch.const 0
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Separate an analytic germ at infinity into a polynomial and a tail
vanishing at infinity. -/
theorem Branch.decompose (hf : Branch f) :
    ∃ (P : ℂ[X]) (a : ℂ → ℂ), AnalyticAt ℂ a 0 ∧ a 0 = 0 ∧
      ∀ᶠ k in atTop, f k = P.eval (k:ℂ) + a ((k:ℂ)⁻¹) := by
  obtain ⟨m,g,hg,h⟩ := hf
  obtain ⟨F,hF,he⟩ := hg.exists_eq_sum_add_pow_mul (m+1)
  let c (i : ℕ) := iteratedDeriv i g 0 / (i.factorial : ℂ)
  refine ⟨∑ i ∈ range (m+1), C (c i) * X^(m-i), fun z => z * F z,
    analyticAt_id.mul hF,by simp,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with k hk hk'
  have hne : (k:ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  rw [hk,he,mul_add,Finset.mul_sum,eval_finsetSum]
  congr 1
  · refine sum_congr rfl ?_
    intro i hi
    have hil : i ≤ m := by simpa using mem_range.mp hi
    have hp : (k:ℂ)^m = (k:ℂ)^(m-i)*(k:ℂ)^i := by rw [← pow_add,Nat.sub_add_cancel hil]
    rw [smul_eq_mul,eval_mul,eval_C,eval_pow,eval_X,hp,inv_pow]
    unfold c
    field_simp
  · rw [smul_eq_mul,inv_pow,pow_succ]
    field_simp

private theorem int_small {m : ℤ} (h : ‖(m:ℂ)‖ < 1) : (m:ℂ) = 0 := by
  rw [Complex.norm_intCast,abs_lt] at h
  have hl : (-1:ℤ) < m := by exact_mod_cast h.1
  have hu : m < (1:ℤ) := by exact_mod_cast h.2
  exact_mod_cast (show m = 0 by omega)

private lemma zero_tail {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hz : a 0 = 0)
    (hs : ¬Sparse s)
    (hi : ∀ᶠ k in atTop, s k → ∃ m : ℤ, a ((k:ℂ)⁻¹) = m) :
    ∀ᶠ k : ℕ in atTop, a ((k:ℂ)⁻¹) = 0 := by
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h|h
  · exact inv_nat_tendsto.eventually h
  have hlim := ha.continuousAt.tendsto.comp inv_nat_tendsto
  rw [hz] at hlim
  have hne : Tendsto (fun k : ℕ => (k:ℂ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨inv_nat_tendsto,?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact inv_ne_zero (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0)
  exfalso
  apply hs
  apply sparse_of_eventually
  filter_upwards [hi,hne.eventually h,Metric.tendsto_nhds.mp hlim 1 one_pos] with k hi hne hlt
  intro hk
  obtain ⟨m,hm⟩ := hi hk
  simp only [Function.comp_apply, dist_zero_right, hm] at hlt
  exact hne (hm.trans (int_small hlt))

private lemma periodic_tail {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hz : a 0 = 0)
    {h : ℕ} (hh : 0 < h)
    (hp : ∀ᶠ k : ℕ in atTop, a ((k:ℂ)⁻¹) = a (((k+h:ℕ):ℂ)⁻¹)) :
    ∀ᶠ k : ℕ in atTop, a ((k:ℂ)⁻¹) = 0 := by
  obtain ⟨N,hN⟩ := hp.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N] with k hk
  have he : ∀ m : ℕ, a (((k+m*h:ℕ):ℂ)⁻¹) = a ((k:ℂ)⁻¹) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,← hN _ (by omega)]
      exact ih
  have hg : Tendsto (fun m : ℕ => k+m*h) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => le_trans (Nat.le_mul_of_pos_right m hh)
      (Nat.le_add_left _ _)) tendsto_id
  have hlim := ha.continuousAt.tendsto.comp (inv_nat_tendsto.comp hg)
  rw [hz] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall
    (fun m => (he m).symm))) hlim

private lemma remove_polynomial (P : ℂ[X]) {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0)
    (hz : a 0 = 0) (hs : ¬Sparse s)
    (hi : ∀ᶠ k in atTop, s k → ∃ m : ℤ, P.eval (k:ℂ) + a ((k:ℂ)⁻¹) = m) :
    ∀ᶠ k : ℕ in atTop, a ((k:ℂ)⁻¹) = 0 := by
  induction P using WellFounded.induction (InvImage.wf (@Polynomial.degree ℂ _) wellFounded_lt) generalizing a s with
  | h P ih =>
    by_cases hp : P = 0
    · apply zero_tail ha hz hs
      simpa only [hp,eval_zero,zero_add] using hi
    obtain ⟨h,hh,hS⟩ := shift_overlap hs
    let q := P - taylor (h:ℂ) P
    have hq : q.degree < P.degree :=
      degree_sub_lt_left (degree_taylor P _).symm hp (leadingCoeff_taylor _ _).symm
    let v := fun x : ℂ => x / (1 + (h:ℂ)*x)
    have hv : AnalyticAt ℂ v 0 :=
      analyticAt_id.fun_div (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (by simp)
    have hv₀ : v 0 = 0 := by simp [v]
    have hva : AnalyticAt ℂ a (v 0) := hv₀.symm ▸ ha
    let b := fun z => a z - a (v z)
    have hb : AnalyticAt ℂ b 0 := ha.sub (hva.comp hv)
    have hb₀ : b 0 = 0 := by simp [b,hv₀]
    have he : ∀ᶠ k : ℕ in atTop, v ((k:ℂ)⁻¹) = (((k+h:ℕ):ℂ)⁻¹) := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have hkh : (k:ℂ) + h ≠ 0 := by exact_mod_cast (show k+h ≠ 0 by omega)
      simp only [v,Nat.cast_add]
      field_simp [hk']
    have hi' : ∀ᶠ k in atTop, s k ∧ s (k+h) → ∃ m : ℤ, q.eval (k:ℂ) + b ((k:ℂ)⁻¹) = m := by
      filter_upwards [hi,(tendsto_add_atTop_nat h).eventually hi,he] with k hi hj he
      rintro ⟨hk,hk'⟩
      obtain ⟨u,hu⟩ := hi hk
      obtain ⟨w,hw⟩ := hj hk'
      refine ⟨u-w,?_⟩
      rw [Int.cast_sub,← hu,← hw,Nat.cast_add]
      simp only [q,eval_sub,taylor_apply,eval_comp,eval_add,eval_C,eval_X,b,he,Nat.cast_add]
      ring
    have h₀ := ih q hq hb hb₀ hS hi'
    apply periodic_tail ha hz hh
    filter_upwards [h₀,he] with k hk he
    rw [← he]
    exact sub_eq_zero.mp hk

/-- A branch with integer values on a piecewise syndetic set is a
polynomial on the positive integers outside a finite initial interval. -/
theorem Branch.polynomial (hf : Branch f) (hs : ¬Sparse s)
    (hi : ∀ᶠ k in atTop, s k → ∃ m : ℤ, f k = m) :
    ∃ P : ℂ[X], ∀ᶠ k in atTop, f k = P.eval (k:ℂ) := by
  obtain ⟨P,a,ha,hz,h⟩ := hf.decompose
  have e : ∀ᶠ k in atTop, s k → ∃ m : ℤ, P.eval (k:ℂ) + a ((k:ℂ)⁻¹) = m := by
    filter_upwards [h,hi] with k hk hi'
    rwa [← hk]
  refine ⟨P,?_⟩
  filter_upwards [h,remove_polynomial P ha hz hs e] with k hk h₀
  rw [hk,h₀,add_zero]

end TaylorGalois.Prescription.Specialization
