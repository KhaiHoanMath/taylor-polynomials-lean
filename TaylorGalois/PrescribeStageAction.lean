import TaylorGalois.PrescribePackage
import TaylorGalois.PrescribeLift

/-!
# Independent swaps at a stage

The coordinates used for the independent rows are simultaneous
rational scalings of the reciprocals of the new roots. The old roots
are scaled without inversion. Both operations are injective and
Galois-equivariant.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset Equiv
open TaylorGalois.Hutchinson.Morse

variable {a c : ℕ → ℚ} {n k : ℕ} {b : Prop} [Decidable b]

def Root (P : ℚ[X]) (z : Qbar) := (P.map (algebraMap ℚ Qbar)).eval z = 0

theorem root_complex {P : ℚ[X]} {z : Qbar} (hz : Root P z) :
    (P.map (algebraMap ℚ ℂ)).eval (inc z) = 0 := by
  have h := congrArg inc hz
  rw [map_zero] at h
  change inc.toRingHom _ = _ at h
  rw [← eval₂_at_apply,← eval_map,Polynomial.map_map] at h
  have he : inc.toRingHom.comp (algebraMap ℚ Qbar) = algebraMap ℚ ℂ := by
    ext
    simp
  rwa [he] at h

theorem root_segment_ne {r d : ℕ} (ha : a r ≠ 0) {z : Qbar}
    (h : Root (segment a r d) z) : z ≠ 0 := by
  rintro rfl
  unfold Root at h
  rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_segment,if_pos (Nat.zero_le _),Nat.add_zero] at h
  exact (_root_.map_ne_zero (algebraMap ℚ Qbar)).mpr ha h

/-- The active labels in a stage. Zero indicates an ordinary section,
and positive u excludes the distinguished integer root of the section. -/
def active (a : ℕ → ℚ) (n u : ℕ) : Option (Fin n) → Qbar → Prop
  | none, z => Root (oldProduct a n) z
  | some i, z => Root (segment a i.val (n+1-i.val)) z ∧ (i.val = 0 → z ≠ -(u:Qbar))

def SwapsAt (a : ℕ → ℚ) (n u : ℕ) : Prop :=
  ∀ (i : Fin n) (x y : Qbar), active a n u (some i) x → active a n u (some i) y →
    ∃ φ : AutQ, ∀ j z, active a n u j z →
      φ z = if j = some i then swap x y z else z

theorem segment_agree (hac : ∀ i < n+1, c i = a i) (r d : ℕ) (hd : r+d ≤ n) :
    segment c r d = segment a r d := by
  unfold segment
  refine sum_congr rfl fun j hj => ?_
  rw [hac _ (by have := mem_range.mp hj;omega)]

theorem old_agree (hac : ∀ i < n+1, c i = a i) : oldProduct c n = oldProduct a n := by
  unfold oldProduct
  refine congrArg (· * X) (prod_congr rfl fun s hs => prod_congr rfl fun r hr =>
    segment_agree hac r (s-r) ?_)
  have := mem_range.mp hs
  have := mem_range.mp hr
  omega

def coefficient (a : ℕ → ℚ) (n : ℕ) (b : Prop) [Decidable b] (k : ℕ) :=
  -(control a n b).eval (-((k:ℚ)⁻¹ ^ (n+1).factorial))

theorem coefficient_eq (ha : a 0 ≠ 0) (hk : 0 < k) :
    coefficient a n b k = if b then
      reflected a n (k^(n+1).factorial) * ((k^(n+1).factorial:ℕ):ℚ)⁻¹
      else ((k^(n+1).factorial:ℕ):ℚ)⁻¹ := by
  by_cases hB : b
  · rw [coefficient,control,if_pos hB,if_pos hB,← reflected_row ha (pow_pos hk _) n,
      Nat.cast_pow,← inv_pow]
  · simp [coefficient,control,hB]

theorem coefficient_small (ha : ∀ i < n+1, 0 < a i) (b : Prop) [Decidable b]
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, 0 < coefficient a n b k ∧ (coefficient a n b k : ℝ) < η := by
  have ht : Tendsto (fun k : ℕ => k^(n+1).factorial) atTop atTop :=
    tendsto_pow_atTop (Nat.factorial_pos _).ne'
  have hi : Tendsto (fun u : ℕ => (u:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_small (ha n (by omega)) hη),
    ht.eventually (hi.eventually (gt_mem_nhds hη))] with k hk hk' h
  rw [coefficient_eq (ha 0 (by omega)).ne' hk]
  split
  · exact hk'
  · refine ⟨by positivity,?_⟩
    push_cast
    simpa only [Nat.cast_pow] using h

theorem pointed_root (ha : a 0 ≠ 0) (hk : 0 < k)
    (hac : ∀ i < n+1, c i = a i) (hc : c (n+1) = coefficient a n b k) (hB : b) :
    (trunc c (n+1)).IsRoot (-((k^(n+1).factorial:ℕ):ℚ)) := by
  rw [coefficient_eq ha hk,if_pos hB] at hc
  let u := k^(n+1).factorial
  have hu : 0 < u := pow_pos hk _
  have hu' : (u:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have he : trunc c (n+1) = trunc c n + monomial (n+1) (c (n+1)) := by
    simp only [trunc,segment,sum_range_succ _ (n+1),Nat.zero_add]
  change (trunc c (n+1)).eval (-(u:ℚ)) = 0
  have e : trunc c n = trunc a n := segment_agree hac 0 n (by omega)
  rw [he,eval_add,eval_monomial,e,hc,
    ← reflected_eval a n hu,pow_succ]
  change reflected a n u * (-(u:ℚ))^n + reflected a n u * (u:ℚ)⁻¹ *
    ((-(u:ℚ))^n * -(u:ℚ)) = 0
  field_simp
  ring

theorem stage_support (ha : ∀ i < n+1, 0 < a i) (_hk : 0 < k)
    (hac : ∀ i < n+1, c i = a i) (hc : c (n+1) = coefficient a n b k)
    (i : Fin n) {A : Cover}
    (hP : Presents A k (fun y => (nextRow a n i).eval y =
      ((control a n b).map (algebraMap ℚ ℂ)).eval (-((k:ℂ)⁻¹^(n+1).factorial)) ∧
      (b ∧ i.val = 0 → y ≠ -((k:ℂ)⁻¹^(n+1).factorial)))) :
    Supports A k (active c n (if b then k^(n+1).factorial else 0) (some i)) := by
  obtain ⟨s,hs,h⟩ := hP
  apply supports_reciprocal hs
  rintro z ⟨hz,hz'⟩
  have h₁ : c i.val ≠ 0 := by rw [hac _ (by omega)];exact (ha _ (by omega)).ne'
  have hn : inc z ≠ 0 := (_root_.map_ne_zero inc).mpr (root_segment_ne h₁ hz)
  apply (h _).mpr
  constructor
  · have he := reversal_identity c i.val (n+1-i.val) (inv_ne_zero hn)
    have he' : reversal c i.val (n+1-i.val) = nextRow a n i := by
      rw [← map_row,row_agree hac _ _ (by omega),map_row,nextRow]
    rw [he',show i.val+(n+1-i.val) = n+1 by omega,hc,eval_add,eval_C,
      inv_inv,root_complex hz,mul_zero] at he
    have ht : (coefficient a n b k : ℂ) = -((control a n b).map
        (algebraMap ℚ ℂ)).eval (-((k:ℂ)⁻¹^(n+1).factorial)) := by
      let φ := algebraMap ℚ ℂ
      have heval := eval₂_at_apply (p:=control a n b) φ (-((k:ℚ)⁻¹^(n+1).factorial))
      rw [map_neg,map_pow,map_inv₀,map_natCast,← eval_map] at heval
      rw [heval]
      exact map_neg φ _
    rw [ht,← sub_eq_add_neg,sub_eq_zero] at he
    exact he
  · rintro ⟨hB,h₀⟩ ho
    apply hz' h₀
    apply inc.injective
    rw [if_pos hB,map_neg,map_natCast,Nat.cast_pow]
    have e := congrArg (fun v : ℂ => v⁻¹) ho
    simpa [inv_pow] using e

/-- Each new row admits independent transpositions over all old roots. -/
theorem stage_choice (hn : 1 ≤ n) (ha : ∀ i < n+1, 0 < a i) (hs : Stage n a)
    (b : Prop) [Decidable b] {η : ℝ} (hη : 0 < η) :
    ∃ t : ℚ, 0 < t ∧ (t:ℝ) < η ∧ ∀ c : ℕ → ℚ, (∀ i < n+1, c i = a i) → c (n+1) = t →
      ∃ u : ℕ, (¬b → u = 0) ∧ (b → 0 < u ∧ (trunc c (n+1)).IsRoot (-(u:ℚ))) ∧
        SwapsAt c n u := by
  obtain ⟨A,L,hL,ho,hw,hA⟩ := stage_package hn ha hs b
  obtain ⟨k,⟨hki,hkp⟩,hk,hpos,hlt⟩ :=
    (hA.and_eventually ((eventually_gt_atTop 0).and (coefficient_small ha b hη))).exists
  refine ⟨coefficient a n b k,hpos,hlt,?_⟩
  intro c hac hc
  let u := if b then k^(n+1).factorial else 0
  refine ⟨u,fun h => if_neg h,fun h => ?_,?_⟩
  · rw [show u = _ from if_pos h]
    exact ⟨pow_pos hk _,pointed_root (ha 0 (by omega)).ne' hk hac hc h⟩
  have H : ∀ j, Supports (A j) k (active c n u j) := by
    intro j
    cases j with
    | none =>
      apply supports_scaled hL
      intro z hz
      change Root (oldProduct c n) z at hz
      rw [old_agree hac] at hz
      exact ho k _ (root_complex hz)
    | some i => exact stage_support ha hk hac hc i (hkp i)
  exact fun i _ _ hx hy => independent_swap hki H (hw i) hx hy

end TaylorGalois.Prescription.Specialization
