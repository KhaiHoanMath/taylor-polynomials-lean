import Mathlib.Analysis.SpecificLimits.Basic
import TaylorGalois.ReciprocalRow
import TaylorGalois.Hutchinson
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# Prescribing the irreducible sections

An unconditional variant of the construction in §2. In a selected degree we
take the reciprocal of a fresh prime as the new coefficient. The endpoint
valuation forces irreducibility for *all* segments ending at this index. In
the other degrees we use the negative-integer-root substitution of the paper.
The stronger symmetric-group prescription needs additional specialization.
-/

noncomputable section

namespace TaylorGalois.Prescription

open Polynomial Finset Filter Topology
open TaylorGalois.Reciprocal

/-- The segment of degree d beginning at position r. -/
def segment (a : ℕ → ℚ) (r d : ℕ) : ℚ[X] :=
  ∑ j ∈ range (d+1), monomial j (a (r+j))

abbrev trunc (a : ℕ → ℚ) (n : ℕ) := segment a 0 n

theorem coeff_segment (a : ℕ → ℚ) (r d i : ℕ) :
    (segment a r d).coeff i = if i ≤ d then a (r+i) else 0 := by
  simp [segment, finsetSum_coeff, coeff_monomial, mem_range]

theorem degree_segment {a : ℕ → ℚ} {r d : ℕ} (h : a (r+d) ≠ 0) :
    (segment a r d).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [coeff_segment, not_le.mpr hi])
  · simpa [coeff_segment] using h

theorem map_segment (a : ℕ → ℚ) (r d : ℕ) :
    (segment a r d).map (algebraMap ℚ ℝ) =
      Hutchinson.segment (fun i => a i) r d := by
  simp [segment, Hutchinson.segment, Polynomial.map_sum, map_monomial, C_mul_X_pow_eq_monomial]

/-- The endpoint case of the same valuation argument used for the reciprocal rows. -/
theorem endpoint_irreducible {f : ℚ[X]} {v : DiscreteOrder ℚ} {n : ℕ}
    (h : TwoEdge v f n) (hd : f.natDegree = n) : Irreducible f := by
  constructor
  · intro hu
    exact (ne_of_gt (natDegree_pos_iff_degree_pos.mp (h.special_pos.trans_le h.special_le)))
      (isUnit_iff_degree_eq_zero.mp hu)
  intro g k hf
  subst f
  obtain ⟨hg,hk⟩ := mul_ne_zero_iff.mp h.ne_zero
  by_cases hg' : g.natDegree = 0
  · exact .inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg, hg']; simp))
  by_cases hk' : k.natDegree = 0
  · exact .inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hk, hk']; simp))
  have := h.factor_degrees (Nat.pos_of_ne_zero hg') (Nat.pos_of_ne_zero hk')
  rw [natDegree_mul hg hk] at hd
  omega

/-- A prime larger than both numerator and denominator is a unit place. -/
theorem val_zero {q : ℚ} {p : ℕ} (hq : q ≠ 0)
    (hp : q.num.natAbs + q.den < p) : padicValRat p q = 0 := by
  have hn : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have h₁ : ¬ p ∣ q.num.natAbs :=
    fun h => (show q.num.natAbs < p by omega).not_ge (Nat.le_of_dvd (by omega) h)
  have h₂ : ¬ p ∣ q.den :=
    fun h => (show q.den < p by omega).not_ge (Nat.le_of_dvd q.den_pos h)
  simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd h₁,
    padicValNat.eq_zero_of_not_dvd h₂]

/-- The same new coefficient works for every segment ending at n. -/
theorem prime_choice {a : ℕ → ℚ} {n : ℕ} (ha : ∀ i < n, 0 < a i)
    {η : ℝ} (hη : 0 < η) :
    ∃ t : ℚ, 0 < t ∧ (t : ℝ) < η ∧ ∀ b : ℕ → ℚ, (∀ i < n, b i = a i) → b n = t →
      ∀ r < n, Irreducible (segment b r (n-r)) := by
  let H (i : ℕ) := (a i).num.natAbs + (a i).den
  obtain ⟨m,hm⟩ := exists_nat_gt (η⁻¹)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes ((range n).sup H + m + 1)
  have : Fact p.Prime := ⟨hpr⟩
  have hp₀ := hpr.pos
  have hlt : η⁻¹ < (p : ℝ) := hm.trans_le (by exact_mod_cast (show m ≤ p by omega))
  refine ⟨(p:ℚ)⁻¹, by positivity, ?_, ?_⟩
  · rw [Rat.cast_inv, Rat.cast_natCast]
    exact (inv_lt_comm₀ (by positivity) hη).mpr hlt
  intro b hprev hb r hr
  have hunit (i : ℕ) (hi : i < n) : padicValRat p (b i) = 0 := by
    rw [hprev i hi]
    have hi' : H i ≤ (range n).sup H := le_sup (f := H) (mem_range.mpr hi)
    exact val_zero (ha i hi).ne' (show H i < p by omega)
  have htop : (segment b r (n-r)).coeff (n-r) = (p:ℚ)⁻¹ := by
    simp [coeff_segment, Nat.add_sub_of_le hr.le, hb]
  have hdeg : (segment b r (n-r)).natDegree = n-r := by
    apply degree_segment
    rw [Nat.add_sub_of_le hr.le, hb]
    positivity
  have hneg : padicValRat p ((p:ℚ)⁻¹) = -1 := by
    rw [padicValRat.inv, padicValRat.self hpr.one_lt]
  refine endpoint_irreducible (v := pOrder p) ?_ hdeg
  constructor
  · simpa [coeff_segment, hprev r hr] using (ha r hr).ne'
  · simpa [pOrder, coeff_segment] using hunit r hr
  · rw [← coeff_natDegree, hdeg, htop]
    exact hneg.le.trans (by decide)
  · rw [htop]
    positivity
  · rw [htop]
    exact hneg
  · intro i hi hcoeff
    by_cases hid : i ≤ n-r
    · rw [coeff_segment, if_pos hid]
      exact (hunit (r+i) (by omega)).ge
    · simp [coeff_segment, hid] at hcoeff

/-- Evaluate the reversal of the known prefix at -1/u. -/
def reflected (a : ℕ → ℚ) (d u : ℕ) : ℚ :=
  ∑ j ∈ range (d+1), a j * (-(u:ℚ)⁻¹) ^ (d-j)

theorem reflected_tendsto (a : ℕ → ℚ) (d : ℕ) :
    Tendsto (reflected a d) atTop (𝓝 (a d)) := by
  have h : Tendsto (fun u : ℕ => (u:ℚ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : (∑ j ∈ range (d+1), a j * (-(0:ℚ)) ^ (d-j)) = a d := by
    rw [sum_range_succ]
    have e : (∑ j ∈ range d, a j * (-(0:ℚ)) ^ (d-j)) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hj))]
    rw [e]
    simp
  rw [← he]
  exact tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (h.neg.pow (d-j)))

theorem reflected_eval (a : ℕ → ℚ) (d : ℕ) {u : ℕ} (hu : 0 < u) :
    reflected a d u * (-(u:ℚ)) ^ d = (trunc a d).eval (-(u:ℚ)) := by
  have hu' : -(u:ℚ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hu.ne')
  simp only [reflected, sum_mul, trunc, segment, eval_finsetSum, eval_monomial, zero_add]
  apply sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : (-(u:ℚ)) ^ d = (-(u:ℚ)) ^ (d-j) * (-(u:ℚ)) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [he, ← inv_neg, inv_pow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hu')]

/-- Forcing a negative integer root, with an arbitrarily small new coefficient. -/
theorem root_choice {a : ℕ → ℚ} {d : ℕ} (ha : 0 < a d) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℚ, 0 < t ∧ (t : ℝ) < η ∧ ∀ b : ℕ → ℚ, (∀ i < d+1, b i = a i) →
      b (d+1) = t → ∃ u : ℕ, 0 < u ∧ (trunc b (d+1)).IsRoot (-(u:ℚ)) := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hη
  have hq₀ : 0 < q := by exact_mod_cast hq
  have hi : Tendsto (fun u : ℕ => (u:ℚ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hr := reflected_tendsto a d
  have hz : Tendsto (fun u : ℕ => reflected a d u * (u:ℚ)⁻¹) atTop (𝓝 0) := by
    simpa using hr.mul hi
  obtain ⟨u,hu,hpos,hlt⟩ := ((eventually_gt_atTop 0).and
    ((hr.eventually (lt_mem_nhds ha)).and (hz.eventually (gt_mem_nhds hq₀)))).exists
  change 0 < reflected a d u at hpos
  change reflected a d u * (u:ℚ)⁻¹ < q at hlt
  refine ⟨reflected a d u * (u:ℚ)⁻¹, by positivity, lt_trans (by exact_mod_cast hlt) hq', ?_⟩
  intro b hold hnew
  refine ⟨u, hu, ?_⟩
  have hb : trunc b d = trunc a d := by
    unfold trunc segment
    refine sum_congr rfl (fun j hj => ?_)
    rw [Nat.zero_add, hold j (mem_range.mp hj)]
  have he : trunc b (d+1) = trunc b d + monomial (d+1) (b (d+1)) := by
    simp only [trunc, segment, sum_range_succ _ (d+1), Nat.zero_add]
  rw [Polynomial.IsRoot, he, hb, eval_add, eval_monomial, hnew, ← reflected_eval a d hu,
    pow_succ]
  have hnu : (u:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  field_simp
  ring

/-- Data known once a coefficient has been chosen. -/
def Bounds (ε : ℕ → ℝ) (n : ℕ) (a : ℕ → ℚ) : Prop :=
  (a n : ℝ) < ε n ∧ (a n : ℝ) < ((2:ℝ) ^ (n^2))⁻¹ ∧
  4 * a (n-2) * a n < a (n-1)^2

/-- A step may prescribe a property uniformly in all future coefficients. -/
def Step (P : ℕ → (ℕ → ℚ) → Prop) : Prop :=
  ∀ n, 2 ≤ n → ∀ a : ℕ → ℚ, (∀ i < n, 0 < a i) →
    ∀ η : ℝ, 0 < η → ∃ t : ℚ, 0 < t ∧ (t : ℝ) < η ∧
      ∀ b : ℕ → ℚ, (∀ i < n, b i = a i) → b n = t → P n b

/-- Strong recursion with a prefix of positive rational coefficients. -/
private theorem recurse (R : ℕ → (ℕ → ℚ) → Prop)
    (step : ∀ n (a : ℕ → ℚ), (∀ i < n, 0 < a i) →
      ∃ t : ℚ, 0 < t ∧ ∀ b : ℕ → ℚ, (∀ i < n, b i = a i) → b n = t → R n b) :
    ∃ a : ℕ → ℚ, (∀ n, 0 < a n) ∧ ∀ n, R n a := by
  let S := {x : ℚ // 0 < x}
  let extend (n : ℕ) (g : ∀ i, i < n → S) (i : ℕ) : ℚ :=
    if h : i < n then (g i h).val else 1
  have good (n : ℕ) (g : ∀ i, i < n → S) : ∀ i < n, 0 < extend n g i := by
    intro i hi
    simpa only [extend, dif_pos hi] using (g i hi).property
  have aux (n : ℕ) (g : ∀ i, i < n → S) :
      ∃ t : S, ∀ b : ℕ → ℚ, (∀ i < n, b i = extend n g i) → b n = t.val → R n b := by
    obtain ⟨x,hx,h⟩ := step n (extend n g) (good n g)
    exact ⟨⟨x,hx⟩,h⟩
  let f (n : ℕ) (g : ∀ i, i < n → S) : S := (aux n g).choose
  let u : ℕ → S := fun n => Nat.strongRecOn n f
  refine ⟨fun i => (u i).val, fun i => (u i).property, fun n => ?_⟩
  apply (aux n (fun i _ => u i)).choose_spec
  · intro i hi
    simp only [extend, dif_pos hi]
  · exact congrArg Subtype.val (Nat.strongRecOn_eq f n)

/-- The bound in §2 is folded into a positive stage parameter before each choice. -/
theorem construct {P : ℕ → (ℕ → ℚ) → Prop} (hp : Step P)
    {ε : ℕ → ℝ} (hε : ∀ n, 2 ≤ n → 0 < ε n) :
    ∃ a : ℕ → ℚ, a 0 = 1 ∧ a 1 = 1 ∧ (∀ i, 0 < a i) ∧
      ∀ n, 2 ≤ n → Bounds ε n a ∧ P n a := by
  let R (n : ℕ) (a : ℕ → ℚ) := (n < 2 → a n = 1) ∧ (2 ≤ n → Bounds ε n a ∧ P n a)
  have hR : ∀ n (a : ℕ → ℚ), (∀ i < n, 0 < a i) →
      ∃ t : ℚ, 0 < t ∧ ∀ b : ℕ → ℚ, (∀ i < n, b i = a i) → b n = t → R n b := by
    intro n a ha
    by_cases hn : n < 2
    · exact ⟨1,one_pos,fun _ _ he => ⟨fun _ => he,fun h => (hn.not_ge h).elim⟩⟩
    have h2 : 2 ≤ n := by omega
    let q := a (n-1)^2 / (4*a (n-2))
    have hden : 0 < 4*a (n-2) := mul_pos (by norm_num) (ha _ (by omega))
    have hq : 0 < q := div_pos (pow_pos (ha _ (by omega)) 2) hden
    let η := min (ε n) (min (((2:ℝ) ^ (n^2))⁻¹) (q:ℝ))
    have hη : 0 < η := lt_min (hε n h2) (lt_min (by positivity) (by exact_mod_cast hq))
    obtain ⟨t,ht,ht',htp⟩ := hp n h2 a ha η hη
    obtain ⟨h1,h23⟩ := lt_min_iff.mp ht'
    obtain ⟨h2',h3⟩ := lt_min_iff.mp h23
    refine ⟨t,ht,fun b hb he => ⟨fun h => (hn h).elim,fun _ => ⟨?_,htp b hb he⟩⟩⟩
    unfold Bounds
    rw [he,hb (n-1) (by omega), hb (n-2) (by omega)]
    have htq : t < q := by exact_mod_cast h3
    exact ⟨h1,h2',by rw [mul_comm]; exact (lt_div_iff₀ hden).mp htq⟩
  obtain ⟨a,ha,h⟩ := recurse R hR
  exact ⟨a,(h 0).1 (by decide),(h 1).1 (by decide),ha,fun n => (h n).2⟩

def Pattern (B : Set ℕ) (n : ℕ) (a : ℕ → ℚ) : Prop :=
  ((n = 2 ∨ n ∈ B) → ∀ r < n, Irreducible (segment a r (n-r))) ∧
  (3 ≤ n → n ∉ B → ∃ u : ℕ, 0 < u ∧ (trunc a n).IsRoot (-(u:ℚ)))

theorem pattern_step (B : Set ℕ) : Step (Pattern B) := by
  intro n hn a ha η hη
  by_cases h : n = 2 ∨ n ∈ B
  · obtain ⟨t,ht,ht',hprop⟩ := prime_choice ha hη
    exact ⟨t,ht,ht',fun b hb he => ⟨fun _ => hprop b hb he,
      fun h3 hB => (hB (h.resolve_left (by omega))).elim⟩⟩
  · cases n with
    | zero => omega
    | succ d =>
      obtain ⟨t,ht,ht',hprop⟩ := root_choice (ha d (by omega)) hη
      exact ⟨t,ht,ht',fun b hb he => ⟨fun he' => (h he').elim,fun _ _ => hprop b hb he⟩⟩

/-- Explicit analytic and arithmetic properties of the constructed sequence. -/
structure Realization (B : Set ℕ) (ε : ℕ → ℝ) (a : ℕ → ℚ) : Prop where
  start : a 0 = 1 ∧ a 1 = 1
  pos : ∀ j, 0 < a j
  bounds : ∀ n, 2 ≤ n → Bounds ε n a
  pattern : ∀ n, 2 ≤ n → Pattern B n a

theorem realize (B : Set ℕ) {ε : ℕ → ℝ} (hε : ∀ n, 2 ≤ n → 0 < ε n) :
    ∃ a : ℕ → ℚ, Realization B ε a := by
  obtain ⟨a,h0,h1,ha,h⟩ := construct (pattern_step B) hε
  exact ⟨a,⟨⟨h0,h1⟩,ha,fun n hn => (h n hn).1,fun n hn => (h n hn).2⟩⟩

namespace Realization
variable {B : Set ℕ} {a : ℕ → ℚ} {ε : ℕ → ℝ}

theorem ratios (h : Realization B ε a) (j : ℕ) :
    4 * (a j : ℝ) * (a (j+2) : ℝ) < (a (j+1) : ℝ)^2 := by
  have h' := (h.bounds (j+2) (by omega)).2.2
  simp only [Nat.add_sub_cancel, show j+2-1 = j+1 by omega] at h'
  exact_mod_cast h'

/-- Every nonconstant finite segment has exactly its degree in simple negative roots. -/
theorem real_roots (h : Realization B ε a) (r d : ℕ) :
    let f := (segment a r d).map (algebraMap ℚ ℝ)
    f.natDegree = d ∧ f.Splits ∧ f.Separable ∧ ∀ x ∈ f.roots, x < 0 := by
  rw [map_segment]
  exact Hutchinson.segment_roots (fun j => by exact_mod_cast h.pos j) h.ratios r d

theorem irreducible_iff (h : Realization B ε a) {n : ℕ} (hn : 3 ≤ n) :
    Irreducible (trunc a n) ↔ n ∈ B := by
  have hp := h.pattern n (by omega)
  constructor
  · intro hi
    by_contra hnot
    obtain ⟨u,_,hu⟩ := hp.2 hn hnot
    have hd : (trunc a n).natDegree = n :=
      degree_segment (by simpa using (h.pos n).ne')
    exact hi.not_isRoot_of_natDegree_ne_one (by omega) hu
  · intro hB
    simpa [trunc] using hp.1 (.inr hB) 0 (by omega)

end Realization
end TaylorGalois.Prescription
