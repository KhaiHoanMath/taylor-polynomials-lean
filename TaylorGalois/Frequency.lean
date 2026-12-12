import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Frequencies of prescribed Taylor labels

This file proves the counting and limit assertions of the cluster-set corollary in
§7, independently of the Galois realization. The indexing convention omits degrees
one and two and keeps the denominator `N`. The construction rounds cumulative
sums on factorial blocks. This also proves the limit assertion for approximating
sequences without needing an effective rate of convergence.
-/

open Filter Topology Finset
open scoped Classical

noncomputable section

namespace TaylorGalois.Frequency

/-- Cesàro mean, with value zero at the empty prefix. -/
def mean (x : ℕ → ℝ) (N : ℕ) : ℝ := (N : ℝ)⁻¹ * ∑ j ∈ range N, x j

/-- The zeroth index in a sum represents degree one. -/
def digit (B : Set ℕ) (j : ℕ) : ℝ := if j + 1 ∈ B then 1 else 0

/-- The frequency convention of §1, omitting the first two degrees. -/
def freq (B : Set ℕ) : ℕ → ℝ := mean (digit (B ∩ Set.Ici 3))

/-- Symmetric, alternating and other frequencies, in that order. -/
def triple (S A O : Set ℕ) (N : ℕ) : ℝ × ℝ × ℝ := (freq S N, freq A N, freq O N)

theorem sum_digit (B : Set ℕ) (N : ℕ) :
    ∑ j ∈ range N, digit B j = (((range N).filter (fun j => j + 1 ∈ B)).card : ℝ) :=
  sum_boole (fun j => j + 1 ∈ B) (range N)

theorem freq_eq_card (B : Set ℕ) (N : ℕ) :
    freq B N = (((Icc 3 N).filter (· ∈ B)).card : ℝ) / N := by
  unfold freq mean
  rw [sum_digit, div_eq_inv_mul]
  congr 2
  apply Finset.card_bij (fun j _ => j + 1)
  · simp only [mem_filter, mem_range, Set.mem_inter_iff, Set.mem_Ici, mem_Icc]
    exact fun j hj => ⟨⟨hj.2.2, hj.1⟩, hj.2.1⟩
  · exact fun _ _ _ _ h => Nat.succ.inj h
  · simp only [mem_filter, mem_range, Set.mem_inter_iff, Set.mem_Ici, mem_Icc]
    intro j hj
    have hj3 := hj.1.1
    have hjN := hj.1.2
    refine ⟨j - 1, ⟨by omega, ?_, by omega⟩, by omega⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact hj.2

theorem mean_sub (x y : ℕ → ℝ) (N : ℕ) :
    mean (fun n => x n - y n) N = mean x N - mean y N := by
  simp only [mean, sum_sub_distrib, mul_sub]

theorem mean_const (t : ℝ) {N : ℕ} (hN : 0 < N) :
    mean (fun _ => t) N = t := by
  have : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [mean, sum_const, card_range, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ this t

theorem mean_mem {x : ℕ → ℝ} {a b : ℝ} (hx : ∀ n, x n ∈ Set.Icc a b)
    {N : ℕ} (hN : 0 < N) : mean x N ∈ Set.Icc a b := by
  have h : 0 ≤ (N : ℝ)⁻¹ := by positivity
  constructor
  · calc
      a = mean (fun _ => a) N := (mean_const _ hN).symm
      _ ≤ mean x N := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hx i).1) h
  · calc
      mean x N ≤ mean (fun _ => b) N :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hx i).2) h
      _ = b := mean_const _ hN

theorem tendsto_mean_sub_of_eventuallyEq {x y : ℕ → ℝ} (h : x =ᶠ[atTop] y) :
    Tendsto (fun N => mean x N - mean y N) atTop (𝓝 0) := by
  have h' : Tendsto (fun n => x n - y n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with n hn
    simp [hn]
  simpa only [mean, sum_sub_distrib, mul_sub] using h'.cesaro

theorem tendsto_freq_sub_of_eventuallyEq {S T : Set ℕ}
    (h : ∀ᶠ n in atTop, n ∈ S ↔ n ∈ T) :
    Tendsto (fun N => freq S N - freq T N) atTop (𝓝 0) := by
  apply tendsto_mean_sub_of_eventuallyEq
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with n hn
  simp [digit, hn]

/-- If two scalar sequences differ by a null sequence they have the same
limits, including along any indices tending to infinity. -/
theorem tendsto_of_error {x y : ℕ → ℝ} {t : ℝ}
    (he : Tendsto (fun n => x n - y n) atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 t)) :
    Tendsto x atTop (𝓝 t) := by
  simpa only [sub_add_cancel, zero_add] using he.add hy

theorem cluster_iff_of_error {x y : ℕ → ℝ} {t : ℝ}
    (he : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    MapClusterPt t atTop x ↔ MapClusterPt t atTop y := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hlim⟩ := h.tendsto_subseq
    have he' : Tendsto (fun n => y n - x n) atTop (𝓝 0) := by
      simpa only [neg_sub, neg_zero] using he.neg
    exact MapClusterPt.of_comp hφ.tendsto_atTop
      (tendsto_of_error (x := y ∘ φ) (he'.comp hφ.tendsto_atTop) hlim).mapClusterPt
  · intro h
    obtain ⟨φ, hφ, hlim⟩ := h.tendsto_subseq
    exact MapClusterPt.of_comp hφ.tendsto_atTop
      (tendsto_of_error (x := x ∘ φ) (he.comp hφ.tendsto_atTop) hlim).mapClusterPt

/-! ## Rounding and realization of any single density -/

/-- Round a cumulative sum to an integer, and mark each positive degree where
the integer increases. When all coordinates lie in `[0,1]`, the jumps are binary. -/
def rounded (x : ℕ → ℝ) : Set ℕ :=
  {k | ⌊∑ j ∈ range (k - 1), x j⌋₊ < ⌊∑ j ∈ range k, x j⌋₊}

/-- The rounded count differs by strictly less than one from the target sum
at every prefix, before dropping degrees one and two. -/
theorem sum_rounded (x : ℕ → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    ∑ j ∈ range N, digit (rounded x) j = (⌊∑ j ∈ range N, x j⌋₊ : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h₀ : 0 ≤ ∑ j ∈ range n, x j := sum_nonneg fun j _ => (hx j).1
    have h₁ : ⌊∑ j ∈ range n, x j⌋₊ ≤ ⌊∑ j ∈ range (n + 1), x j⌋₊ := by
      rw [sum_range_succ]
      exact Nat.floor_mono (le_add_of_nonneg_right (hx n).1)
    have h₂ : ⌊∑ j ∈ range (n + 1), x j⌋₊ ≤ ⌊∑ j ∈ range n, x j⌋₊ + 1 := by
      rw [sum_range_succ, ← Nat.floor_add_one h₀]
      exact Nat.floor_mono (add_le_add_right (hx n).2 _)
    simp only [digit, rounded, Set.mem_ofPred_eq, Nat.add_sub_cancel]
    split
    · have : ⌊∑ j ∈ range (n + 1), x j⌋₊ = ⌊∑ j ∈ range n, x j⌋₊ + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    · have : ⌊∑ j ∈ range (n + 1), x j⌋₊ = ⌊∑ j ∈ range n, x j⌋₊ := by omega
      rw [this, add_zero]

theorem tendsto_rounding_error (x : ℕ → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N => mean (digit (rounded x)) N - mean x N) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => -(N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, neg_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ ?_
  · intro N
    simp only [mean, sum_rounded x hx, ← mul_sub]
    have h := Nat.lt_floor_add_one (∑ j ∈ range N, x j)
    have h' := mul_le_mul_of_nonneg_left
      (show (-1 : ℝ) ≤ (⌊∑ j ∈ range N, x j⌋₊ : ℝ) - ∑ j ∈ range N, x j by linarith)
      (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
    simpa only [mul_neg, mul_one] using h'
  · intro N
    simp only [mean, sum_rounded x hx, sub_nonpos]
    exact mul_le_mul_of_nonneg_left
      (Nat.floor_le (sum_nonneg fun i _ => (hx i).1)) (by positivity)

/-- The degree set of the rounded sequence, with the first two degrees omitted. -/
def selected (x : ℕ → ℝ) := rounded x ∩ Set.Ici 3

theorem tendsto_selected_error (x : ℕ → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N => freq (selected x) N - mean x N) atTop (𝓝 0) := by
  have h : Tendsto (fun N => freq (selected x) N - mean (digit (rounded x)) N)
      atTop (𝓝 0) := by
    apply tendsto_mean_sub_of_eventuallyEq
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp [selected, digit, hn]
  simpa only [sub_add_sub_cancel, add_zero] using h.add (tendsto_rounding_error x hx)

/-- No rate of convergence of the approximants is required. -/
theorem tendsto_selected {x : ℕ → ℝ} {δ : ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (h : Tendsto x atTop (𝓝 δ)) :
    Tendsto (freq (selected x)) atTop (𝓝 δ) :=
  tendsto_of_error (tendsto_selected_error x hx) h.cesaro

theorem exists_density {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ B : Set ℕ, B ⊆ Set.Ici 3 ∧ Tendsto (freq B) atTop (𝓝 δ) :=
  ⟨selected (fun _ => δ), Set.inter_subset_right,
    tendsto_selected (fun _ => ⟨h0, h1⟩) tendsto_const_nhds⟩

/-! ## Realization of an entire closed interval of cluster points -/

private theorem exists_end (i : ℕ) : ∃ n : ℕ, i < (n + 1).factorial :=
  ⟨i, Nat.lt_of_succ_le (Nat.self_le_factorial _)⟩

/-- The successive blocks end just before `(n+1)!`. -/
def block (i : ℕ) : ℕ := Nat.find (exists_end i)

theorem block_eq {i n : ℕ} (h₁ : n.factorial ≤ i) (h₂ : i < (n + 1).factorial) :
    block i = n := by
  apply (Nat.find_eq_iff (exists_end i)).mpr
  exact ⟨h₂, fun _ hm => not_lt.mpr ((Nat.factorial_le hm).trans h₁)⟩

/-- At the end of a block, the previous blocks occupy at most `1/(n+1)`
of the prefix. The entries all lie in `[0,1]`. -/
theorem end_error {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    |mean (x ∘ block) (n + 1).factorial - x n| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
  have hsum : ∑ j ∈ range (n + 1).factorial, (x (block j) - x n) =
      ∑ j ∈ range n.factorial, (x (block j) - x n) := by
    rw [← sum_range_add_sum_Ico _ (Nat.factorial_le (Nat.le_succ n))]
    apply add_eq_left.mpr
    apply sum_eq_zero
    intro j hj
    obtain ⟨hl, hu⟩ := mem_Ico.mp hj
    rw [block_eq hl hu, sub_self]
  have hbound : |∑ j ∈ range n.factorial, (x (block j) - x n)| ≤ (n.factorial : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range n.factorial, |x (block j) - x n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range n.factorial, (1 : ℝ) := by
        refine sum_le_sum fun j _ => abs_le.mpr ⟨?_, ?_⟩
        · linarith [(hx (block j)).1, (hx n).2]
        · linarith [(hx (block j)).2, (hx n).1]
      _ = _ := by simp
  have hm : mean (x ∘ block) (n + 1).factorial - x n =
      mean (fun j => x (block j) - x n) (n + 1).factorial := by
    change _ = mean (fun j => (x ∘ block) j - x n) (n + 1).factorial
    rw [mean_sub (x ∘ block) (fun _ => x n), mean_const _ (Nat.factorial_pos _)]
  rw [hm, mean, hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤
    ((n + 1).factorial : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  have hf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm _ ((↑(n + 1) : ℝ)⁻¹),
      mul_assoc, inv_mul_cancel₀ hf, mul_one, one_div]

theorem tendsto_end_error {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => mean (x ∘ block) (n + 1).factorial - x n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [neg_zero] using h.neg) h ?_ ?_
  · intro n
    exact (abs_le.mp (end_error hx n)).1
  · intro n
    exact (abs_le.mp (end_error hx n)).2

private theorem exists_targets {a b : ℝ} (hab : a ≤ b) :
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, MapClusterPt t atTop x := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  obtain ⟨y, hy⟩ := TopologicalSpace.exists_dense_seq (Set.Icc a b)
  refine ⟨fun n => y (Nat.unpair n).1, fun n => (y _).property, ?_⟩
  intro t ht
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨j, hj⟩ := hy.exists_dist_lt (⟨t, ht⟩ : Set.Icc a b) hε
  rw [frequently_atTop]
  intro N
  refine ⟨Nat.pair j N, Nat.right_le_pair j N, ?_⟩
  rw [Nat.unpair_pair]
  apply hεs
  rw [Metric.mem_ball, dist_comm]
  exact hj

/-- Every interval of admissible symmetric frequencies occurs as the exact
cluster set of the counting function of a set of degrees at least three. -/
theorem exists_cluster {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ B : Set ℕ, B ⊆ Set.Ici 3 ∧
      ∀ t : ℝ, MapClusterPt t atTop (freq B) ↔ t ∈ Set.Icc a b := by
  obtain ⟨x, hx, hcluster⟩ := exists_targets hab
  have hx' : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1 :=
    fun n => ⟨ha.trans (hx n).1, (hx n).2.trans hb⟩
  refine ⟨selected (x ∘ block), Set.inter_subset_right, fun t => ?_⟩
  rw [cluster_iff_of_error (tendsto_selected_error (x ∘ block) (fun _ => hx' _))]
  constructor
  · intro h
    obtain ⟨φ, hφ, hlim⟩ := h.tendsto_subseq
    apply isClosed_Icc.mem_of_tendsto hlim
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi
    exact mean_mem (x := x ∘ block) (fun _ => hx _) hi
  · intro ht
    have hφ : Tendsto (fun n : ℕ => (n + 1).factorial) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.self_le_factorial (n + 1)) (tendsto_add_atTop_nat 1)
    apply MapClusterPt.of_comp hφ
    exact (cluster_iff_of_error (x := mean (x ∘ block) ∘ fun n : ℕ => (n + 1).factorial)
      (y := x) (tendsto_end_error hx')).mpr (hcluster t ht)

/-- The full interval example precludes convergence. -/
theorem exists_no_density :
    ∃ B : Set ℕ, B ⊆ Set.Ici 3 ∧ ¬ ∃ δ : ℝ, Tendsto (freq B) atTop (𝓝 δ) := by
  obtain ⟨B, hB, hc⟩ := exists_cluster (a := 0) (b := 1) le_rfl zero_le_one le_rfl
  refine ⟨B, hB, ?_⟩
  rintro ⟨δ, h⟩
  have un : ∀ t ∈ Set.Icc (0 : ℝ) 1, t = δ := by
    intro t ht
    obtain ⟨φ, hφ, htφ⟩ := ((hc t).mpr ht).tendsto_subseq
    exact tendsto_nhds_unique htφ (h.comp hφ.tendsto_atTop)
  exact zero_ne_one ((un 0 ⟨le_rfl, zero_le_one⟩).trans
    (un 1 ⟨zero_le_one, le_rfl⟩).symm)

end TaylorGalois.Frequency
