import TaylorGalois.FrequencyTransfer

/-!
# Effective prescriptions for limiting frequencies

Inputs are rational sequences tending to the desired endpoints.
Neither a rate of convergence nor a real comparison is needed.
The intervals may degenerate to a single point.
-/

namespace TaylorGalois.Frequency
open Filter Topology Finset

/-- Clamp rational input to the unit interval. -/
def clip (q : ℚ) : ℚ := max 0 (min 1 q)

/-- Read off the positive jumps of rounded partial sums. -/
def jumps (q : ℕ → ℚ) (n : ℕ) : Bool :=
  decide (⌊∑ j ∈ range (n-1), q j⌋₊ < ⌊∑ j ∈ range n, q j⌋₊)

theorem labels_jumps (q : ℕ → ℚ) :
    labels (jumps q) = selected (fun n => (q n : ℝ)) := by
  ext n
  simp only [labels,jumps,Set.mem_ofPred_eq,decide_eq_true_eq,selected,Set.mem_inter_iff,rounded,Set.mem_Ici]
  simp only [← Rat.cast_sum,← Int.floor_toNat,Rat.floor_cast,and_comm]

theorem clip_mem (q : ℚ) : (clip q : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  simp only [clip,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem tendsto_clip {q : ℕ → ℚ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n => (clip (q n):ℝ)) atTop (𝓝 t) := by
  simpa only [clip,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,
    min_eq_right ht.2,max_eq_right ht.1] using
    (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := (1:ℝ))).min h)

/-- Labels prescribing one limit. -/
def singleLabels (q : ℕ → ℚ) := jumps (clip ∘ q)

theorem singleLabels_limit {q : ℕ → ℚ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 t)) :
    Tendsto (freq (labels (singleLabels q))) atTop (𝓝 t) := by
  rw [singleLabels,labels_jumps]
  exact tendsto_selected (fun _ => clip_mem _) (tendsto_clip ht h)

/-- Every nonnegative rational occurs arbitrarily far out. -/
def sample (n : ℕ) : ℚ :=
  let p := Nat.unpair (Nat.unpair n).1
  (p.1:ℚ) / p.2

theorem sample_repeats {q : ℚ} (hq : 0 ≤ q) (N : ℕ) : ∃ n ≥ N, sample n = q := by
  refine ⟨Nat.pair (Nat.pair q.num.natAbs q.den) N,Nat.right_le_pair _ _,?_⟩
  have he : (q.num.natAbs:ℤ) = q.num := by
    rw [Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hq)]
  simp only [sample,Nat.unpair_pair]
  rw [← Int.cast_natCast,he,Rat.num_div_den]

/-- Clamp the samples to a real interval for the limiting argument. -/
noncomputable def target (a b : ℝ) (n : ℕ) := max a (min b (sample n:ℝ))

theorem target_mem {a b : ℝ} (hab : a ≤ b) (n : ℕ) : target a b n ∈ Set.Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem target_cluster {a b t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc a b) :
    MapClusterPt t atTop (target a b) := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
  have hq0 : 0 ≤ q := by exact_mod_cast ha.trans (ht.1.trans hq.le)
  rw [frequently_atTop]
  intro N
  obtain ⟨n,hn,he⟩ := sample_repeats hq0 N
  refine ⟨n,hn,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,target,he]
  have hl := (le_min ht.2 hq.le).trans (le_max_right a _)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  have hu : max a (min b (q:ℝ)) ≤ q := max_le (ht.1.trans hq.le) (min_le_right _ _)
  linarith

/-- The ideal block targets have exactly the requested cluster interval. -/
theorem mean_cluster {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (t : ℝ) :
    MapClusterPt t atTop (mean (target a b ∘ block)) ↔ t ∈ Set.Icc a b := by
  constructor
  · intro h
    obtain ⟨φ,hφ,hlim⟩ := h.tendsto_subseq
    apply isClosed_Icc.mem_of_tendsto hlim
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi
    exact mean_mem (x := target a b ∘ block) (fun _ => target_mem hab _) hi
  · intro ht
    have hu (n) : target a b n ∈ Set.Icc (0:ℝ) 1 :=
      ⟨ha.trans (target_mem hab n).1,(target_mem hab n).2.trans hb⟩
    have hφ : Tendsto (fun n : ℕ => (n + 1).factorial) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.self_le_factorial (n + 1)) (tendsto_add_atTop_nat 1)
    apply MapClusterPt.of_comp hφ
    exact (cluster_iff_of_error (x := mean (target a b ∘ block) ∘ fun n => (n+1).factorial)
      (y := target a b) (tendsto_end_error hu)).mpr (target_cluster ha ht)

theorem block_tendsto : Tendsto block atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n.factorial] with i hi
  have h : i < (block i + 1).factorial := by
    unfold block
    exact Nat.find_spec (p := fun n => i < (n+1).factorial)
      ⟨i,Nat.lt_of_succ_le (Nat.self_le_factorial _)⟩
  by_contra! he
  exact h.not_ge ((Nat.factorial_le he).trans hi)

/-- Clip the endpoints independently. The inputs may differ from their
limiting ordering or range at finite stages. -/
def stageTarget (p q : ℕ → ℚ) (n : ℕ) : ℚ :=
  max (clip (p n)) (min (clip (q n)) (sample n))

theorem stageTarget_mem (p q : ℕ → ℚ) (n : ℕ) :
    (stageTarget p q n : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  rw [stageTarget,Rat.cast_max,Rat.cast_min]
  exact ⟨(clip_mem _).1.trans (le_max_left _ _),
    max_le (clip_mem _).2 ((min_le_left _ _).trans (clip_mem _).2)⟩

theorem target_error {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {p q : ℕ → ℚ} (hp : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 a))
    (hq : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun n => (stageTarget p q n:ℝ) - target a b n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have h₁ := tendsto_clip ⟨ha,hab.trans hb⟩ hp
  have h₂ := tendsto_clip ⟨ha.trans hab,hb⟩ hq
  filter_upwards [Metric.tendsto_nhds.mp h₁ ε he,Metric.tendsto_nhds.mp h₂ ε he] with n hn hm
  rw [Real.dist_eq] at hn hm
  rw [Real.dist_eq,sub_zero,stageTarget,Rat.cast_max,Rat.cast_min,target]
  apply (abs_max_sub_max_le_max _ _ _ _).trans_lt
  apply max_lt hn
  exact (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt hm (by simpa only [sub_self,abs_zero] using he))

/-- A computable label for an entire interval of subsequential limits. -/
def intervalLabels (p q : ℕ → ℚ) := jumps (stageTarget p q ∘ blockNat)

theorem intervalLabels_cluster {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {p q : ℕ → ℚ} (hp : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 a))
    (hq : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 b)) (t : ℝ) :
    MapClusterPt t atTop (freq (labels (intervalLabels p q))) ↔ t ∈ Set.Icc a b := by
  let x : ℕ → ℝ := fun n => stageTarget p q (block n)
  have h : Tendsto (fun n => x n - (target a b ∘ block) n) atTop (𝓝 0) :=
    (target_error ha hab hb hp hq).comp block_tendsto
  have h' : Tendsto (fun n => mean x n - mean (target a b ∘ block) n) atTop (𝓝 0) := by
    simp only [← mean_sub]
    exact h.cesaro
  rw [intervalLabels,labels_jumps,funext blockNat_eq]
  change MapClusterPt t atTop (freq (selected x)) ↔ _
  rw [cluster_iff_of_error (tendsto_selected_error x (fun n => stageTarget_mem p q _))]
  exact (cluster_iff_of_error h').trans (mean_cluster ha hab hb t)

end TaylorGalois.Frequency
