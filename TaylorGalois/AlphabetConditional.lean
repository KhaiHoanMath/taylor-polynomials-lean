import TaylorGalois.AlphabetEffective

/-!
# Conditional sums on prefix cylinders

Finite-horizon conditional costs are computed with rational arithmetic,
including the contributions already determined by the prefix.
-/

namespace TaylorGalois.Alphabet

open Finset MeasureTheory
open scoped ENNReal Function

variable {L : ℕ} [NeZero L]

/-- Rational version of the convolved 26-letter law. -/
def chances (i : Fin L) : ℚ :=
  ∑ j ∈ range 26, ∑ z ∈ range (L-25), if j+z = i.val then
    (Fourier26.weight j : ℚ) / 3276 / (↑(L-25 : ℕ):ℚ) else 0

omit [NeZero L] in
theorem chances_cast (i : Fin L) : (chances i : ℝ) = Fourier26.spread L i.val := by
  unfold chances Fourier26.spread Fourier26.law
  push_cast
  refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  split <;> push_cast <;> rfl

def matchesBlock (a : Block L) (w : Word L) := ∀ i : Fin a.1, w i.val = read a i.val

instance (a : Block L) (w : Word L) : Decidable (matchesBlock a w) := by
  unfold matchesBlock
  infer_instance

def cyl (a : Block L) : Set (Word L) := {w | matchesBlock a w}

theorem cyl_iff (a : Block L) (w : Word L) :
    w ∈ cyl a ↔ ∀ i < a.1, w i = read a i :=
  ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.isLt⟩

theorem cyl_pi (a : Block L) :
    cyl a = (↑(range a.1) : Set ℕ).pi (fun i => {read a i}) := by
  ext w
  rw [cyl_iff]
  exact forall_congr' fun i => by simp

theorem cyl_measurable (a : Block L) : MeasurableSet (cyl a) := by
  rw [cyl_pi]
  exact (isOpen_set_pi (finite_toSet _) fun _ _ => isOpen_discrete _).measurableSet

theorem cyl_cut (u w : Word L) (m : ℕ) :
    u ∈ cyl (cut w m) ↔ ∀ i < m, u i = w i := by
  rw [cyl_iff]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [read_cut (m := m) w hi]

def child (a : Block L) (b : Fin L) := cut (Function.update (read a) a.1 b) (a.1 + 1)

theorem cyl_child (a : Block L) (b : Fin L) (w : Word L) :
    w ∈ cyl (child a b) ↔ w ∈ cyl a ∧ w a.1 = b := by
  rw [child,cyl_cut,cyl_iff]
  constructor
  · intro h
    exact ⟨fun i hi => (h i (by omega)).trans (Function.update_of_ne hi.ne _ _),
      (h a.1 (by omega)).trans (Function.update_self _ _ _)⟩
  · rintro ⟨h,hb⟩ i hi
    by_cases he : i = a.1
    · subst i; simpa using hb
    · rw [Function.update_of_ne he]
      exact h _ (by omega)

def mass (q : Fin L → ℚ) (a : Block L) : ℚ :=
  ∏ i ∈ range a.1, q (read a i)

variable (q : Fin L → ℚ)

noncomputable def law := iid (fun i => (q i : ℝ))

omit [NeZero L] in
theorem prob_law (hp : ∀ i, 0 < (q i : ℝ)) (hs : ∑ i, (q i : ℝ) = 1) :
    IsProbabilityMeasure (law q) := by
  let := distribution_prob hp hs
  unfold law iid
  infer_instance

variable (hp : ∀ i, 0 < (q i : ℝ)) (hs : ∑ i, (q i : ℝ) = 1)
include hp hs

theorem mass_eq (a : Block L) : (mass q a : ℝ) = (law q).real (cyl a) := by
  have := distribution_prob hp hs
  rw [mass,measureReal_def,cyl_pi,law,iid,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),ENNReal.toReal_prod]
  push_cast
  exact prod_congr rfl fun i _ => by rw [distribution_singleton,ENNReal.toReal_ofReal (hp _).le]

theorem mass_pos (a : Block L) : 0 < (law q).real (cyl a) := by
  rw [← mass_eq q hp hs,mass]
  push_cast
  exact prod_pos fun _ _ => hp _

theorem child_sum (a : Block L) (S : Set (Word L)) (hS : MeasurableSet S) :
    (law q).real (cyl a ∩ S) = ∑ b, (law q).real (cyl (child a b) ∩ S) := by
  let := prob_law q hp hs
  have he : cyl a ∩ S = ⋃ b, cyl (child a b) ∩ S := by
    ext w
    simp [cyl_child]
  rw [he]
  apply measureReal_iUnion_fintype _ (fun _ => (cyl_measurable _).inter hS)
  intro i j hij
  refine Set.disjoint_left.mpr fun w hi hj => hij ?_
  exact ((cyl_child _ i w).mp hi.1).2.symm.trans ((cyl_child _ j w).mp hj.1).2


/-- Exact probability of an event determined by the first n letters. -/
def finiteSum (n : ℕ) (P : Word L → Prop) [DecidablePred P] : ℚ :=
  ∑ x : Fin n → Fin L, if P (read ⟨n,x⟩) then mass q ⟨n,x⟩ else 0

theorem finiteSum_eq (n : ℕ) (P : Word L → Prop) [DecidablePred P]
    (hP : ∀ v w : Word L, (∀ i < n, v i = w i) → (P v ↔ P w)) :
    (finiteSum q n P : ℝ) = (law q).real {w | P w} := by
  let := prob_law q hp hs
  let U : (Fin n → Fin L) → Set (Word L) :=
    fun x => if P (read ⟨n,x⟩) then cyl ⟨n,x⟩ else ∅
  have he : {w | P w} = ⋃ x, U x := by
    ext w
    change P w ↔ _
    rw [Set.mem_iUnion]
    constructor
    · intro h
      have h' : P (read (cut w n)) :=
        (hP _ w (fun i hi => read_cut w hi)).mpr h
      refine ⟨(cut w n).2,?_⟩
      rw [show U (cut w n).2 = cyl (cut w n) from if_pos h']
      exact (cyl_cut _ _ _).mpr fun _ _ => rfl
    · rintro ⟨x,hx⟩
      unfold U at hx
      split at hx
      · exact (hP _ _ ((cyl_iff _ _).mp hx)).mpr ‹_›
      · contradiction
  have hsub (x : Fin n → Fin L) : U x ⊆ cyl ⟨n,x⟩ := by
    unfold U
    split <;> simp
  have hd : Pairwise (Disjoint on U) := by
    intro x y hxy
    refine Set.disjoint_left.mpr fun w hx hy => hxy ?_
    funext i
    have h : read ⟨n,x⟩ i.val = read ⟨n,y⟩ i.val :=
      (hsub _ hx i).symm.trans (hsub _ hy i)
    simpa [read] using h
  have hm (x) : MeasurableSet (U x) := by
    unfold U
    split
    · apply cyl_measurable
    · exact MeasurableSet.empty
  rw [he,measureReal_iUnion_fintype hd hm,finiteSum,Rat.cast_sum]
  apply sum_congr rfl
  intro x _
  unfold U
  split
  · exact mass_eq q hp hs _
  · simp

omit hp hs in
theorem event_agree {j : ℕ} {w v : Word L} (h : ∀ i < j+1, w i = v i) :
    w ∈ event L j ↔ v ∈ event L j := by
  have he : row ℚ w (j+1) = row ℚ v (j+1) := by
    unfold row
    refine sum_congr rfl fun i hi => ?_
    have hh : letter w i = letter v i := by
      cases i with
      | zero => rfl
      | succ i => exact h i (by simpa using hi)
    rw [hh]
  change (¬ (Means.symmetric (row ℚ w (j+1)) ∨ Means.alternating (row ℚ w (j+1))) ∧ _) ↔
    (¬ (Means.symmetric (row ℚ v (j+1)) ∨ Means.alternating (row ℚ v (j+1))) ∧ _)
  rw [he]

def eventCode (a : Block L) (j : ℕ) (w : Word L) : Prop :=
  matchesBlock a w ∧ 3 ≤ j+1 ∧ other w (j+1) = true

instance (a : Block L) (j : ℕ) (w : Word L) : Decidable (eventCode a j w) := by
  unfold eventCode
  infer_instance

omit hp hs in
theorem eventCode_iff (a : Block L) (j : ℕ) (w : Word L) :
    eventCode a j w ↔ w ∈ cyl a ∩ event L j := by
  by_cases h : 3 ≤ j+1
  · rw [eventCode,other_iff_mem w h]
    exact and_congr_right fun _ => ⟨fun he => ⟨he.2,h⟩,fun he => ⟨h,he.1⟩⟩
  · simp [eventCode,event,h]

def truncated (a : Block L) (N : ℕ) : ℚ :=
  (∑ j ∈ range N, 1 / ((j:ℚ)+1) * finiteSum q (a.1+j+1) (eventCode a j)) / mass q a

noncomputable def partialCost (a : Block L) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, weight j * (law q).real (cyl a ∩ event L j)

theorem truncated_eq (a : Block L) (N : ℕ) :
    (truncated q a N : ℝ) = partialCost q a N / (law q).real (cyl a) := by
  rw [truncated,partialCost,Rat.cast_div,mass_eq q hp hs,Rat.cast_sum]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  rw [Rat.cast_mul,finiteSum_eq q hp hs]
  · rw [show {w | eventCode a j w} = cyl a ∩ event L j from Set.ext (eventCode_iff a j)]
    simp [weight]
  intro v w h
  rw [eventCode_iff,eventCode_iff,Set.mem_inter_iff,Set.mem_inter_iff,cyl_iff,cyl_iff,
    event_agree (w := v) (v := w) (fun i hi => h i (by omega))]
  exact and_congr_left' (forall_congr' fun i => forall_congr' fun hi => by rw [h i (by omega)])


theorem child_cost_sum (a : Block L) (N : ℕ) :
    partialCost q a N = ∑ b, partialCost q (child a b) N := by
  unfold partialCost
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun j _ => ?_
  rw [child_sum q hp hs a (event L j) (event_measurable j),mul_sum]

omit hp hs in
private theorem min_exists (f : Fin L → ℚ) : ∃ b, ∀ i, f b ≤ f i := by
  obtain ⟨b,_,hb⟩ := exists_min_image univ f univ_nonempty
  exact ⟨b,fun i => hb i (mem_univ i)⟩

def minimize (a : Block L) (N : ℕ) : Fin L :=
  let f := fun b => truncated q (child a b) N
  (Prescription.Effective.search (fun b => ∀ i, f b ≤ f i) (min_exists f)).val

theorem minimize_le (a : Block L) (N : ℕ) :
    (truncated q (child a (minimize q a N)) N : ℝ) ≤ truncated q a N := by
  have hmin (b : Fin L) : truncated q (child a (minimize q a N)) N ≤
      truncated q (child a b) N :=
    let f := fun i => truncated q (child a i) N
    (Prescription.Effective.search (fun i => ∀ j, f i ≤ f j) (min_exists f)).prop b
  have hm : (law q).real (cyl a) = ∑ b, (law q).real (cyl (child a b)) := by
    simpa using child_sum q hp hs a Set.univ MeasurableSet.univ
  rw [truncated_eq q hp hs a,le_div_iff₀ (mass_pos q hp hs _),hm,mul_sum,
    child_cost_sum q hp hs]
  apply sum_le_sum
  intro b _
  rw [← le_div_iff₀ (mass_pos q hp hs _),← truncated_eq q hp hs]
  exact_mod_cast hmin b

end TaylorGalois.Alphabet
