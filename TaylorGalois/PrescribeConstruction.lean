import TaylorGalois.PrescribeReverse

/-!
# Prescribing the full factorization pattern

At every exceptional index the root can be chosen to be the negative
of a perfect n!-th power. This extra flexibility clears the poles of
all the translated row polynomials at once. At every stage the Morse
conditions for the next step are retained by excluding finitely many
parameters.
-/

noncomputable section
namespace TaylorGalois.Prescription
open Polynomial Filter Topology Finset
open TaylorGalois.Hutchinson.Morse Specialization

variable {a : ℕ → ℚ} {B : Set ℕ} {ε : ℕ → ℝ} {n : ℕ}

def Complement (a : ℕ → ℚ) (n : ℕ) : Prop :=
  ∃ u : ℕ, 0 < u ∧ Pointed (trunc a n) u

def ProperAt (a : ℕ → ℚ) (n : ℕ) : Prop :=
  ∀ r, 0 < r → r < n → Irreducible (segment a r (n-r))

theorem Complement.has_root (h : Complement a n) :
    ∃ u : ℕ, 0 < u ∧ (trunc a n).IsRoot (-(u:ℚ)) := by
  obtain ⟨u,hu,Q,_,he⟩ := h
  exact ⟨u,hu,by simp [IsRoot.def,he]⟩

theorem Complement.unique (h : Complement a n) (hn : 3 ≤ n) (ha : a n ≠ 0) :
    ∃ (u : ℕ) (Q : ℚ[X]), 0 < u ∧ Irreducible Q ∧ Q.natDegree = n-1 ∧
      trunc a n = Q * (X - C (-(u:ℚ))) ∧
        ∀ x : ℚ, (trunc a n).IsRoot x ↔ x = -(u:ℚ) := by
  obtain ⟨u,hu,Q,hQ,he⟩ := h
  have hd : (trunc a n).natDegree = n := degree_segment (by simpa using ha)
  rw [he,natDegree_mul hQ.ne_zero (monic_X_sub_C _).ne_zero,natDegree_X_sub_C] at hd
  refine ⟨u,Q,hu,hQ,by omega,he,fun x => ?_⟩
  have hx : Q.eval x ≠ 0 := hQ.not_isRoot_of_natDegree_ne_one (by omega)
  rw [IsRoot.def,he,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,or_iff_right hx,sub_eq_zero]

theorem eventually_small (ha : 0 < a n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u : ℕ in atTop, 0 < reflected a n u * (u:ℚ)⁻¹ ∧
      ((reflected a n u * (u:ℚ)⁻¹ : ℚ):ℝ) < η := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hη
  have hq₀ : 0 < q := by exact_mod_cast hq
  have hi : Tendsto (fun u : ℕ => (u:ℚ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hr := reflected_tendsto a n
  have hz : Tendsto (fun u : ℕ => reflected a n u * (u:ℚ)⁻¹) atTop (𝓝 0) := by
    simpa using hr.mul hi
  filter_upwards [eventually_gt_atTop 0,hr.eventually (lt_mem_nhds ha),
    hz.eventually (gt_mem_nhds hq₀)] with u hu hpos hlt
  change 0 < reflected a n u at hpos
  change reflected a n u * (u:ℚ)⁻¹ < q at hlt
  exact ⟨by positivity,lt_trans (by exact_mod_cast hlt) hq'⟩

/-- Simultaneous specialization of every row at an exceptional index. -/
theorem complement_choice (hn : 2 ≤ n) (ha : ∀ i < n+1, 0 < a i)
    (hs : Stage n a) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℚ, 0 < t ∧ (t:ℝ) < η ∧ ∀ b : ℕ → ℚ, (∀ i < n+1, b i = a i) →
      b (n+1) = t → Complement b (n+1) ∧ ProperAt b (n+1) := by
  let p := (n+1).factorial
  let bad (r k : ℕ) := ¬ Irreducible
    (translated (row a r (n+1-r)) (row a 0 (n+1)) (r=0) p k)
  have hbad := sparse_union (range n) bad (fun r hr => sparse_row hn ha hs r (mem_range.mp hr))
  have hg : ∃ᶠ k in atTop, ¬ (∃ r ∈ range n, bad r k) := by
    intro h
    obtain ⟨m,hm⟩ := hbad 0
    obtain ⟨K,hK⟩ := h.exists_forall_of_atTop
    obtain ⟨k,hk,_,hk'⟩ := hm K
    exact hK k hk (hk' k le_rfl (by omega))
  have ht : Tendsto (fun k : ℕ => k^p) atTop atTop :=
    tendsto_pow_atTop (Nat.factorial_pos _).ne'
  obtain ⟨k,hk,hk',hpos,hlt⟩ := (hg.and_eventually ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_small (ha n (by omega)) hη)))).exists
  refine ⟨reflected a n (k^p) * ((k^p:ℕ):ℚ)⁻¹,hpos,hlt,?_⟩
  intro b hab he
  have hb : b (n+1) ≠ 0 := he.symm ▸ hpos.ne'
  have H (r : ℕ) (hr : r < n) :=
    transfer_row (p:=p) hk' ha hr hab hb he (not_not.mp (fun h => hk ⟨r,mem_range.mpr hr,h⟩))
  refine ⟨⟨k^p,pow_pos hk' _,by simpa using H 0 (by omega)⟩,?_⟩
  intro r hr hr'
  by_cases hrn : r < n
  · simpa only [if_neg hr.ne'] using H r hrn
  have hd : (segment b r (n+1-r)).natDegree = 1 := by
    rw [degree_segment (by rwa [show r+(n+1-r) = n+1 by omega])]
    omega
  apply Polynomial.irreducible_of_degree_eq_one
  rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (n:=0) (by omega)),hd]
  rfl

/-- Keep the previous stage as a hypothesis inside the recursive step.
It is discharged after construction by `stage_step`. -/
def FactorStep (B : Set ℕ) (n : ℕ) (a : ℕ → ℚ) : Prop :=
  ((n = 2 ∨ n ∈ B) → ∀ r < n, Irreducible (segment a r (n-r))) ∧
  (3 ≤ n → n ∉ B → Stage (n-1) a → Complement a n ∧ ProperAt a n)

theorem factor_step (B : Set ℕ) : Step (FactorStep B) := by
  intro n hn a ha η hη
  by_cases h : n = 2 ∨ n ∈ B
  · obtain ⟨t,ht,ht',hprop⟩ := prime_choice ha hη
    exact ⟨t,ht,ht',fun b hb he => ⟨fun _ => hprop b hb he,
      fun _ hB _ => (hB (h.resolve_left (by omega))).elim⟩⟩
  cases n with
  | zero => omega
  | succ n =>
    by_cases hs : Stage n a
    · obtain ⟨t,ht,ht',hprop⟩ := complement_choice
        (by have := mt Or.inl h;omega) ha hs hη
      exact ⟨t,ht,ht',fun b hb he => ⟨fun h' => (h h').elim,fun _ _ _ => hprop b hb he⟩⟩
    · obtain ⟨t,ht,ht',_⟩ := prime_choice ha hη
      exact ⟨t,ht,ht',fun b hb _ => ⟨fun h' => (h h').elim,
        fun _ _ hs' => (hs ((stage_agree hb).mp hs')).elim⟩⟩

/-- A realization with the entire arithmetic factorization pattern,
including all proper segments. -/
structure FactorRealization (B : Set ℕ) (ε : ℕ → ℝ) (a : ℕ → ℚ) : Prop
    extends Realization B ε a where
  stage : ∀ n, 2 ≤ n → Stage n a
  proper : ∀ r d, 0 < r → 0 < d → Irreducible (segment a r d)
  complement : ∀ n, 3 ≤ n → n ∉ B → Complement a n

theorem realize_factors (B : Set ℕ) {ε : ℕ → ℝ} (hε : ∀ n, 2 ≤ n → 0 < ε n) :
    ∃ a : ℕ → ℚ, FactorRealization B ε a := by
  obtain ⟨a,h₀,h₁,ha,H⟩ := construct (stage_step (factor_step B)) hε
  have hs (n : ℕ) (hn : 2 ≤ n) := (H n hn).2.2
  have hc (n : ℕ) (hn : 3 ≤ n) (hB : n ∉ B) :=
    (H n (by omega)).2.1.2 hn hB (hs (n-1) (by omega))
  refine ⟨a,⟨⟨⟨h₀,h₁⟩,ha,fun n hn => (H n hn).1,fun n hn =>
    ⟨(H n hn).2.1.1,fun h hB => (hc n h hB).1.has_root⟩⟩,
    hs,?_,fun n hn hB => (hc n hn hB).1⟩⟩
  intro r d hr hd
  have h : ProperAt a (r+d) := by
    by_cases h : r+d = 2 ∨ r+d ∈ B
    · exact fun i _ hi => (H (r+d) (by omega)).2.1.1 h i hi
    · push Not at h
      exact (hc (r+d) (by omega) h.2).2
  simpa using h r hr (by omega)

theorem FactorRealization.exceptional (h : FactorRealization B ε a)
    (hn : 3 ≤ n) (hB : n ∉ B) :
    ∃ (u : ℕ) (Q : ℚ[X]), 0 < u ∧ Irreducible Q ∧ Q.natDegree = n-1 ∧
      trunc a n = Q * (X - C (-(u:ℚ))) ∧
        ∀ x : ℚ, (trunc a n).IsRoot x ↔ x = -(u:ℚ) :=
  (h.complement n hn hB).unique hn (h.pos n).ne'

end TaylorGalois.Prescription
