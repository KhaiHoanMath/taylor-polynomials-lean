import TaylorGalois.Frequency
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Matrix.Mul

/-!
# From eventual label formulas to the three frequency limits

This module isolates precisely the analytic inputs of the two-means
proposition and the transfer of prescribed sets to frequency cluster sets.
All predicates are allowed to fail at finitely many initial degrees.
-/

open Filter Topology Finset
open scoped Classical

noncomputable section
namespace TaylorGalois.Frequency

/-- The event `B` of alternating containment and the event `D` of having
nonzero square discriminant give these labels at large degrees. -/
def Classified (B D S A O : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, (n ∈ S ↔ n ∈ B ∧ n ∉ D) ∧ (n ∈ A ↔ n ∈ B ∧ n ∈ D) ∧ (n ∈ O ↔ n ∉ B)

/-- The prescription in Theorem A, allowing finitely many exceptions. -/
def Prescribed (B S A O : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, (n ∈ S ↔ n ∈ B) ∧ n ∉ A ∧ (n ∈ O ↔ n ∉ B)

theorem Prescribed.classified {B S A O : Set ℕ} (h : Prescribed B S A O) :
    Classified B ∅ S A O := by
  unfold Classified
  filter_upwards [h] with n hn
  simpa using hn

/-- The means of §7 start at degree one. -/
def proportion (B : Set ℕ) : ℕ → ℝ := mean (digit B)

theorem tendsto_freq_proportion {S B : Set ℕ} (h : ∀ᶠ n in atTop, n ∈ S ↔ n ∈ B) :
    Tendsto (fun n => freq S n - proportion B n) atTop (𝓝 0) := by
  apply tendsto_mean_sub_of_eventuallyEq
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, eventually_ge_atTop 2] with n hn h₂
  simp [digit, hn, h₂]

theorem proportion_diff (B D : Set ℕ) (n : ℕ) :
    proportion (B \ D) n = proportion B n - proportion (B ∩ D) n := by
  unfold proportion
  rw [← mean_sub]
  congr 1
  funext j
  by_cases hb : j + 1 ∈ B <;> by_cases hd : j + 1 ∈ D <;> simp [digit, hb, hd]

theorem proportion_compl (B : Set ℕ) {n : ℕ} (hn : 0 < n) :
    proportion Bᶜ n = 1 - proportion B n := by
  have hd : digit Bᶜ = fun j => 1 - digit B j := by
    funext j
    by_cases hb : j + 1 ∈ B <;> simp [digit, hb]
  unfold proportion
  rw [hd, mean_sub, mean_const _ hn]

theorem Classified.symmetric {B D S A O : Set ℕ} (h : Classified B D S A O) :
    Tendsto (fun n => freq S n - (proportion B n - proportion (B ∩ D) n)) atTop (𝓝 0) := by
  simp_rw [← proportion_diff]
  exact tendsto_freq_proportion (S := S) (B := B \ D) (Eventually.mono h fun _ hn => hn.1)

theorem Classified.alternating {B D S A O : Set ℕ} (h : Classified B D S A O) :
    Tendsto (fun n => freq A n - proportion (B ∩ D) n) atTop (𝓝 0) :=
  tendsto_freq_proportion (S := A) (B := B ∩ D) (Eventually.mono h fun _ hn => hn.2.1)

theorem Classified.other {B D S A O : Set ℕ} (h : Classified B D S A O) :
    Tendsto (fun n => freq O n - (1 - proportion B n)) atTop (𝓝 0) := by
  apply (tendsto_freq_proportion (S := O) (B := Bᶜ) (Eventually.mono h fun _ hn => hn.2.2)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [proportion_compl B hn]

theorem Classified.other_iff {B D S A O : Set ℕ} (h : Classified B D S A O) (o : ℝ) :
    Tendsto (freq O) atTop (𝓝 o) ↔ Tendsto (proportion B) atTop (𝓝 (1 - o)) := by
  have he : Tendsto (fun n => proportion B n - (1 - freq O n)) atTop (𝓝 0) := by
    apply h.other.congr'
    exact Eventually.of_forall (fun n => by ring)
  constructor
  · intro ho
    exact tendsto_of_error (y := fun n => 1 - freq O n) he (tendsto_const_nhds.sub ho)
  · intro hb
    have ht := tendsto_of_error (y := fun n => 1 - proportion B n) h.other
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hb)
    simpa only [sub_sub_cancel] using ht

/-- The exact two-means limit formula. -/
theorem Classified.tendsto {B D S A O : Set ℕ} {θ α : ℝ} (h : Classified B D S A O)
    (hθ : Tendsto (proportion B) atTop (𝓝 θ))
    (hα : Tendsto (proportion (B ∩ D)) atTop (𝓝 α)) :
    Tendsto (triple S A O) atTop (𝓝 (θ - α, α, 1 - θ)) := by
  have hs : Tendsto (freq S) atTop (𝓝 (θ - α)) :=
    tendsto_of_error (y := fun n => proportion B n - proportion (B ∩ D) n)
      h.symmetric (hθ.sub hα)
  have ha := tendsto_of_error h.alternating hα
  have ho : Tendsto (freq O) atTop (𝓝 (1 - θ)) :=
    tendsto_of_error (y := fun n => 1 - proportion B n) h.other (tendsto_const_nhds.sub hθ)
  exact hs.prodMk_nhds (ha.prodMk_nhds ho)

/-- The two means converge exactly when the three frequencies do. -/
theorem Classified.converges_iff {B D S A O : Set ℕ} (h : Classified B D S A O) :
    (∃ z, Tendsto (triple S A O) atTop (𝓝 z)) ↔
      (∃ θ, Tendsto (proportion B) atTop (𝓝 θ)) ∧
      (∃ α, Tendsto (proportion (B ∩ D)) atTop (𝓝 α)) := by
  constructor
  · rintro ⟨⟨s, a, o⟩, hz⟩
    have he : Tendsto (fun n => proportion (B ∩ D) n - freq A n) atTop (𝓝 0) := by
      simpa only [neg_sub, neg_zero] using h.alternating.neg
    exact ⟨⟨1 - o, (h.other_iff o).mp hz.snd_nhds.snd_nhds⟩,
      ⟨a, tendsto_of_error (y := freq A) he hz.snd_nhds.fst_nhds⟩⟩
  · rintro ⟨⟨θ, hθ⟩, ⟨α, hα⟩⟩
    exact ⟨_, h.tendsto hθ hα⟩

/-- All three frequencies are controlled along each subsequence by the
single count of the prescribed symmetric set. -/
theorem Prescribed.tendsto_along {B S A O : Set ℕ} {t : ℝ} (h : Prescribed B S A O)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hB : Tendsto (freq B ∘ φ) atTop (𝓝 t)) :
    Tendsto (triple S A O ∘ φ) atTop (𝓝 (t, 0, 1 - t)) := by
  have hs : Tendsto (freq S ∘ φ) atTop (𝓝 t) :=
    tendsto_of_error (x := freq S ∘ φ)
      ((tendsto_freq_sub_of_eventuallyEq (S := S) (T := B)
        (Eventually.mono h fun _ hn => hn.1)).comp hφ) hB
  have ha : Tendsto (freq A ∘ φ) atTop (𝓝 0) := by
    have := h.classified.alternating
    simp [proportion, mean, digit] at this
    exact this.comp hφ
  have hdiff : Tendsto (fun n => freq O n - (1 - freq B n)) atTop (𝓝 0) := by
    have h' := h.classified.other.add
      (tendsto_freq_proportion (S := B) (B := B) (Eventually.of_forall fun _ => Iff.rfl))
    rw [add_zero] at h'
    apply h'.congr'
    exact Eventually.of_forall (fun n => by ring)
  have ho : Tendsto (freq O ∘ φ) atTop (𝓝 (1 - t)) :=
    tendsto_of_error (x := freq O ∘ φ) (y := fun n => 1 - (freq B ∘ φ) n)
      (hdiff.comp hφ) (tendsto_const_nhds.sub hB)
  exact hs.prodMk_nhds (ha.prodMk_nhds ho)

theorem Prescribed.tendsto {B S A O : Set ℕ} {t : ℝ} (h : Prescribed B S A O)
    (hB : Tendsto (freq B) atTop (𝓝 t)) :
    Tendsto (triple S A O) atTop (𝓝 (t, 0, 1 - t)) :=
  h.tendsto_along (φ := id) tendsto_id hB

theorem Prescribed.cluster_iff {B S A O : Set ℕ} (h : Prescribed B S A O)
    (z : ℝ × ℝ × ℝ) :
    MapClusterPt z atTop (triple S A O) ↔
      ∃ t : ℝ, MapClusterPt t atTop (freq B) ∧ z = (t, 0, 1 - t) := by
  constructor
  · intro hz
    obtain ⟨φ, hφ, hlim⟩ := hz.tendsto_subseq
    have hB : Tendsto (freq B ∘ φ) atTop (𝓝 z.1) :=
      tendsto_of_error (x := freq B ∘ φ) (y := freq S ∘ φ)
        ((tendsto_freq_sub_of_eventuallyEq (S := B) (T := S)
          (Eventually.mono h fun _ hn => hn.1.symm)).comp hφ.tendsto_atTop) hlim.fst_nhds
    exact ⟨z.1, MapClusterPt.of_comp hφ.tendsto_atTop hB.mapClusterPt,
      tendsto_nhds_unique hlim (h.tendsto_along hφ.tendsto_atTop hB)⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨φ, hφ, hlim⟩ := ht.tendsto_subseq
    exact MapClusterPt.of_comp hφ.tendsto_atTop (h.tendsto_along hφ.tendsto_atTop hlim).mapClusterPt

/-- The cluster-set corollary in purely frequency-theoretic form, uniform in
all triples of labels that agree with the prescription in high degrees. -/
theorem exists_triple_cluster {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ B : Set ℕ, B ⊆ Set.Ici 3 ∧ ∀ S A O : Set ℕ, Prescribed B S A O →
      ∀ z : ℝ × ℝ × ℝ, MapClusterPt z atTop (triple S A O) ↔
        ∃ t ∈ Set.Icc a b, z = (t, 0, 1 - t) := by
  obtain ⟨B, hB, hc⟩ := exists_cluster ha hab hb
  refine ⟨B, hB, fun S A O h z => ?_⟩
  simp only [h.cluster_iff, hc]

end TaylorGalois.Frequency

end

/-!
## The disagreement criterion for endpoint frequencies

The pair-count formula is an exact identity. To go back from a vanishing
disagreement probability to convergence, the proof controls a single step
of the running mean and rules out switching between the two endpoints.
-/

open Filter Topology Finset
open scoped Classical

noncomputable section
namespace TaylorGalois.Frequency

/-- The normalized count of disagreeing ordered pairs among the first
`N` degrees, with value zero when the prefix is empty. -/
def energy (B : Set ℕ) (N : ℕ) : ℝ :=
  mean (fun i => mean (fun j => |digit B i - digit B j|) N) N

theorem energy_eq_sum (B : Set ℕ) (N : ℕ) :
    energy B N = ((N : ℝ)⁻¹)^2 *
      ∑ i ∈ range N, ∑ j ∈ range N, |digit B i - digit B j| := by
  simp only [energy, mean, ← mul_sum, pow_two, mul_assoc]

theorem mean_add (x y : ℕ → ℝ) (N : ℕ) :
    mean (fun i => x i + y i) N = mean x N + mean y N := by
  simp only [mean, sum_add_distrib, mul_add]

theorem mean_mul_left (t : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    mean (fun i => t * x i) N = t * mean x N := by
  simp only [mean, ← mul_sum]
  ring

theorem mean_mul_right (t : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    mean (fun i => x i * t) N = mean x N * t := by
  simp only [mean, ← sum_mul, mul_assoc]

theorem digit_mem (B : Set ℕ) (i : ℕ) : digit B i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hi : i + 1 ∈ B <;> simp [digit, hi]

theorem proportion_mem (B : Set ℕ) (n : ℕ) : proportion B n ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [proportion, mean]
  exact mean_mem (digit_mem B) hn

private theorem digit_abs_sub (B : Set ℕ) (i j : ℕ) :
    |digit B i - digit B j| = digit B i + digit B j - 2 * (digit B i * digit B j) := by
  by_cases hi : i + 1 ∈ B <;> by_cases hj : j + 1 ∈ B <;> norm_num [digit, hi, hj]

/-- Counting unequal pairs by multiplying the counts of zeros and ones. -/
theorem energy_eq (B : Set ℕ) (N : ℕ) :
    energy B N = 2 * proportion B N * (1 - proportion B N) := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp [energy, proportion, mean]
  have hrow (i : ℕ) :
      mean (fun j => |digit B i - digit B j|) N =
        digit B i + proportion B N - 2 * (digit B i * proportion B N) := by
    simp only [digit_abs_sub, mean_sub, mean_add, mean_mul_left, mean_const _ h, proportion]
  unfold energy
  simp_rw [hrow]
  rw [mean_sub, mean_add, mean_mul_left, mean_mul_right, mean_const _ h]
  unfold proportion
  ring

theorem proportion_update (B : Set ℕ) {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) + 1) * (proportion B (n + 1) - proportion B n) =
      digit B n - proportion B n := by
  have h₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold proportion mean
  rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- A binary prefix average changes by at most the reciprocal of the new length. -/
theorem proportion_step (B : Set ℕ) {n : ℕ} (hn : 0 < n) :
    |proportion B (n + 1) - proportion B n| ≤ 1 / ((n : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity), mul_comm,
    ← abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity), ← abs_mul, proportion_update B hn]
  obtain ⟨ha, hb⟩ := proportion_mem B n
  obtain ⟨hc, hd⟩ := digit_mem B n
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem stay_side {B : Set ℕ} (h : Tendsto (energy B) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, proportion B n < 1/4) ∨ (∀ᶠ n in atTop, 3/4 < proportion B n) := by
  have hs : ∀ᶠ n in atTop, proportion B n < 1/4 ∨ 3/4 < proportion B n := by
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3/8))] with n hn
    change energy B n < 3/8 at hn
    rw [energy_eq] at hn
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr he.2)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and hs)
  have hinc (n : ℕ) (hn : N ≤ n) :
      |proportion B (n + 1) - proportion B n| ≤ 1/2 := by
    have hp := (hN n hn).1
    have hp' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hp)
    exact (proportion_step B hp).trans
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
  rcases (hN N le_rfl).2 with h₀ | h₁
  · left
    apply eventually_atTop.2
    refine ⟨N, ?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h₀
    | succ n hn ih =>
      rcases (hN (n+1) (by omega)).2 with hl | hr
      · exact hl
      · linarith [(abs_le.mp (hinc n hn)).2]
  · right
    apply eventually_atTop.2
    refine ⟨N, ?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h₁
    | succ n hn ih =>
      rcases (hN (n+1) (by omega)).2 with hl | hr
      · linarith [(abs_le.mp (hinc n hn)).1]
      · exact hr

/-- Vanishing pair disagreement forces a *single* limiting endpoint. -/
theorem energy_tendsto_zero_iff (B : Set ℕ) :
    Tendsto (energy B) atTop (𝓝 0) ↔
      Tendsto (proportion B) atTop (𝓝 0) ∨ Tendsto (proportion B) atTop (𝓝 1) := by
  constructor
  · intro h
    rcases stay_side h with hl | hr
    · left
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun n => (proportion_mem B n).1) ?_
      filter_upwards [hl] with n hn
      rw [energy_eq]
      nlinarith [mul_nonneg (proportion_mem B n).1 (sub_nonneg.mpr hn.le)]
    · right
      have h₀ : Tendsto (fun n => 1 - proportion B n) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
          (Eventually.of_forall fun n => sub_nonneg.mpr (proportion_mem B n).2) ?_
        filter_upwards [hr] with n hn
        rw [energy_eq]
        nlinarith [mul_nonneg (sub_nonneg.mpr (proportion_mem B n).2)
          (sub_nonneg.mpr hn.le)]
      simpa only [sub_sub_cancel, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub h₀
  · intro h
    have hc {a : ℝ} (ha : Tendsto (proportion B) atTop (𝓝 a)) :
        Tendsto (energy B) atTop (𝓝 (2 * a * (1 - a))) := by
      simp_rw [funext (energy_eq B)]
      exact (tendsto_const_nhds.mul ha).mul (tendsto_const_nhds.sub ha)
    rcases h with h | h <;> simpa using hc h

theorem Classified.endpoint_iff {B D S A O : Set ℕ} (h : Classified B D S A O) :
    (Tendsto (freq O) atTop (𝓝 0) ∨ Tendsto (freq O) atTop (𝓝 1)) ↔
      Tendsto (energy B) atTop (𝓝 0) := by
  rw [h.other_iff, h.other_iff, sub_zero, sub_self, energy_tendsto_zero_iff, or_comm]

theorem Classified.all_endpoint_iff {B D S A O : Set ℕ} (h : Classified B D S A O) :
    ((∃ z, Tendsto (triple S A O) atTop (𝓝 z)) ∧
      (Tendsto (freq O) atTop (𝓝 0) ∨ Tendsto (freq O) atTop (𝓝 1))) ↔
      Tendsto (energy B) atTop (𝓝 0) ∧
        (∃ α, Tendsto (proportion (B ∩ D)) atTop (𝓝 α)) := by
  rw [h.converges_iff, h.endpoint_iff]
  constructor
  · exact fun ⟨⟨_, hα⟩, he⟩ => ⟨he, hα⟩
  · rintro ⟨he, hα⟩
    refine ⟨⟨?_, hα⟩, he⟩
    rcases (energy_tendsto_zero_iff B).mp he with h₀ | h₁
    · exact ⟨_, h₀⟩
    · exact ⟨_, h₁⟩

end TaylorGalois.Frequency

end

/-!
## Bounded-test reductions for the density decision problems

Explicit Boolean streams witness nonconvergence, density one and density
one half. Switching between them at the first success of an arbitrary
bounded test gives both directions of the reductions in §7. No assertion
about coding the Galois construction as a recursive function is used.
-/

open Filter Topology Finset

namespace TaylorGalois.Frequency

/-- A decidable set of labels, with the required small degrees removed. -/
def labels (x : ℕ → Bool) : Set ℕ := {n | 3 ≤ n ∧ x n = true}

/-- The factorial block number computed by a bounded search. -/
def blockNat (i : ℕ) : ℕ := Nat.findGreatest (fun j => j.factorial ≤ i) i

theorem blockNat_eq (i : ℕ) : blockNat i = block i := by
  by_cases hi : i = 0
  · subst i
    have h : block 0 = 0 := by
      unfold block
      apply (Nat.find_eq_iff _).mpr
      simp
    simp [blockNat, h]
  obtain ⟨m, hm⟩ : ∃ m, m.factorial ≤ i := ⟨1, by simp; omega⟩
  have hm' : m ≤ i := (Nat.self_le_factorial _).trans hm
  have he := Nat.findGreatest_spec (P := fun j => j.factorial ≤ i) hm' hm
  symm
  apply block_eq he
  by_contra! h
  exact Nat.findGreatest_is_greatest (P := fun j => j.factorial ≤ i) (n := i) (Nat.lt_succ_self _)
    ((Nat.self_le_factorial _).trans h) h

/-- A block stream with arbitrarily large zero and one blocks relative to
the lengths of the preceding prefixes. -/
def oscillating (n : ℕ) : Bool := decide ((Nat.unpair (blockNat (n - 1))).1 ≠ 0)

def full (_ : ℕ) : Bool := true

def half (n : ℕ) : Bool := decide ((n - 1) / 2 < n / 2)

/-- Check the first `n+1` inputs of `test`. -/
def switch (test x y : ℕ → Bool) (n : ℕ) : Bool :=
  if (List.range (n + 1)).any test then y n else x n

/-- Existence of a limiting density for a Boolean stream. -/
def Converges (x : ℕ → Bool) : Prop :=
  ∃ t, Tendsto (freq (labels x)) atTop (𝓝 t)

/-- Convergence to either zero or one. -/
def Endpoint (x : ℕ → Bool) : Prop :=
  Tendsto (freq (labels x)) atTop (𝓝 0) ∨ Tendsto (freq (labels x)) atTop (𝓝 1)

theorem labels_tendsto_iff {x y : ℕ → Bool} (h : x =ᶠ[atTop] y) (t : ℝ) :
    Tendsto (freq (labels x)) atTop (𝓝 t) ↔ Tendsto (freq (labels y)) atTop (𝓝 t) := by
  have he : ∀ᶠ n in atTop, n ∈ labels x ↔ n ∈ labels y := by
    filter_upwards [h] with n hn
    simp [labels, hn]
  exact ⟨tendsto_of_error (tendsto_freq_sub_of_eventuallyEq
    (S := labels y) (T := labels x) (he.mono fun _ hc => hc.symm)),
    tendsto_of_error (tendsto_freq_sub_of_eventuallyEq he)⟩

theorem switch_eventually (test x y : ℕ → Bool) (h : ∃ n, test n = true) :
    switch test x y =ᶠ[atTop] y := by
  obtain ⟨j, hj⟩ := h
  filter_upwards [eventually_ge_atTop j] with n hn
  have he : (List.range (n + 1)).any test = true :=
    List.any_eq_true.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hn), hj⟩
  simp [switch, he]

theorem switch_no (test x y : ℕ → Bool) (h : ¬ ∃ n, test n = true) :
    switch test x y = x := by
  funext n
  have he : ¬ (List.range (n + 1)).any test = true := by
    intro he
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp he
    exact h ⟨j, hj⟩
  simp [switch, he]

theorem tendsto_full : Tendsto (freq (labels full)) atTop (𝓝 1) := by
  have he : Tendsto (fun n => freq (labels full) n - mean (fun _ => 1) n)
      atTop (𝓝 0) := by
    apply tendsto_mean_sub_of_eventuallyEq
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp [labels, digit, full, hn]
  apply tendsto_of_error (y := mean (fun _ => 1)) he
  exact (tendsto_const_nhds (x := (1 : ℝ))).cesaro

theorem tendsto_half : Tendsto (freq (labels half)) atTop (𝓝 (1/2)) := by
  have he : labels half = selected (fun _ => 1/2) := by
    have hf (m : ℕ) : ⌊∑ _j ∈ range m, (1/2 : ℝ)⌋₊ = m / 2 := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      simpa using Nat.floor_div_eq_div (K := ℝ) m 2
    ext n
    simp only [labels, half, selected, rounded, Set.mem_inter_iff, Set.mem_Ici,
      Set.mem_ofPred_eq, decide_eq_true_eq, hf, and_comm]
  rw [he]
  exact tendsto_selected (fun _ => ⟨by norm_num, by norm_num⟩) tendsto_const_nhds

theorem half_not_endpoint : ¬ Endpoint half := by
  rintro (h | h)
  · have he := tendsto_nhds_unique tendsto_half h
    norm_num at he
  · have he := tendsto_nhds_unique tendsto_half h
    norm_num at he

/-- The alternating block stream approaches different limits along the two
families of factorial endpoints. -/
theorem oscillating_not_convergent : ¬ Converges oscillating := by
  let x : ℕ → ℝ := fun n => if (Nat.unpair n).1 ≠ 0 then 1 else 0
  have hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    unfold x
    split <;> simp
  have herr : Tendsto (fun n => freq (labels oscillating) n - mean (x ∘ block) n)
      atTop (𝓝 0) := by
    apply tendsto_mean_sub_of_eventuallyEq
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp [x, digit, labels, oscillating, blockNat_eq, hn]
  have hφ : Tendsto (fun n : ℕ => (n + 1).factorial) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.self_le_factorial (n + 1)) (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n => freq (labels oscillating) (n + 1).factorial - x n)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_add_sub_cancel, add_zero] using
      (herr.comp hφ).add (tendsto_end_error hx)
  rintro ⟨t, ht⟩
  have hlim (a : ℕ) : t = if a ≠ 0 then 1 else 0 := by
    have hp : Tendsto (Nat.pair a) atTop atTop :=
      tendsto_atTop_mono (Nat.right_le_pair a) tendsto_id
    have hax : Tendsto (x ∘ Nat.pair a) atTop (𝓝 (if a ≠ 0 then 1 else 0)) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall (fun n => by simp [x])
    exact tendsto_nhds_unique (ht.comp (hφ.comp hp))
      (tendsto_of_error (x := fun n => freq (labels oscillating) (Nat.pair a n + 1).factorial)
        (he.comp hp) hax)
  have h0 := hlim 0
  have h1 := hlim 1
  norm_num at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

theorem converges_switch_iff (test : ℕ → Bool) :
    Converges (switch test oscillating full) ↔ ∃ n, test n = true := by
  by_cases h : ∃ n, test n = true
  · exact iff_of_true ⟨1, (labels_tendsto_iff (switch_eventually _ _ _ h) 1).mpr tendsto_full⟩ h
  rw [switch_no _ _ _ h]
  exact iff_of_false oscillating_not_convergent h

theorem converges_reverse_iff (test : ℕ → Bool) :
    Converges (switch test full oscillating) ↔ ¬ ∃ n, test n = true := by
  by_cases h : ∃ n, test n = true
  · refine iff_of_false ?_ (not_not.mpr h)
    rintro ⟨t, ht⟩
    exact oscillating_not_convergent
      ⟨t, (labels_tendsto_iff (switch_eventually _ _ _ h) t).mp ht⟩
  rw [switch_no _ _ _ h]
  exact iff_of_true ⟨1, tendsto_full⟩ h

theorem endpoint_switch_iff (test : ℕ → Bool) :
    Converges (switch test half full) ∧
      (Endpoint (switch test half full) ↔ ∃ n, test n = true) := by
  by_cases h : ∃ n, test n = true
  · have ht := (labels_tendsto_iff (switch_eventually test half full h) 1).mpr tendsto_full
    exact ⟨⟨1, ht⟩, iff_of_true (Or.inr ht) h⟩
  rw [switch_no _ _ _ h]
  exact ⟨⟨_, tendsto_half⟩, iff_of_false half_not_endpoint h⟩

theorem endpoint_reverse_iff (test : ℕ → Bool) :
    Converges (switch test full half) ∧
      (Endpoint (switch test full half) ↔ ¬ ∃ n, test n = true) := by
  by_cases h : ∃ n, test n = true
  · have he := labels_tendsto_iff (switch_eventually test full half h)
    refine ⟨⟨_, (he _).mpr tendsto_half⟩, iff_of_false ?_ (not_not.mpr h)⟩
    unfold Endpoint
    rw [he, he]
    exact half_not_endpoint
  rw [switch_no _ _ _ h]
  exact ⟨⟨_, tendsto_full⟩, iff_of_true (Or.inr tendsto_full) h⟩

end TaylorGalois.Frequency

/-!
## A finite-state test for existence of a natural density

Columnwise form of the criterion for automatic labels from §7. For an
automaton with real outputs in the unit interval, we prove that convergence
of the global prefix means is equivalent to convergence to a common value
of every row of the averaged suffix outputs along *any* unbounded sequence
of suffix lengths tending to infinity. The latter may in particular be
the multiples of the lcm in the paper.

For sufficiency we use a single sufficiently large suffix length and a
division with remainder instead of a decomposition by many scales.
-/

open Filter Topology Finset Matrix

noncomputable section
namespace TaylorGalois.Frequency

/-- Mean of the `a`th aligned block of length `L`, starting with block zero. -/
def window (x : ℕ → ℝ) (L a : ℕ) := mean (fun j => x (a * L + j)) L

theorem mean_mul_length (x : ℕ → ℝ) (n : ℕ) :
    (n : ℝ) * mean x n = ∑ i ∈ range n, x i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  exact mul_inv_cancel_left₀ (Nat.cast_pos.mpr hn).ne' _

theorem mean_mul (x : ℕ → ℝ) (m L : ℕ) :
    mean x (m * L) = mean (window x L) m := by
  have he : ∑ i ∈ range (m * L), x i =
      ∑ a ∈ range m, ∑ j ∈ range L, x (a * L + j) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  simp only [mean, window, he, Nat.cast_mul, mul_inv_rev, ← mul_sum]
  ring

theorem window_eq (x : ℕ → ℝ) {L : ℕ} (hL : 0 < L) (a : ℕ) :
    window x L a = ((a : ℝ) + 1) * mean x ((a + 1) * L) -
      a * mean x (a * L) := by
  apply mul_left_cancel₀ (Nat.cast_pos.mpr hL).ne'
  unfold window
  rw [mean_mul_length, mul_sub, ← mul_assoc, ← mul_assoc,
    mul_comm (L : ℝ) ((a : ℝ) + 1), mul_comm (L : ℝ) (a : ℝ),
    ← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.cast_mul, mean_mul_length, mean_mul_length,
    Nat.succ_mul, sum_range_add, add_sub_cancel_left]

theorem window_tendsto_of_mean {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto (mean x) atTop (𝓝 t))
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (a : ℕ) :
    Tendsto (fun k => window x (L k) a) atTop (𝓝 t) := by
  have hl (b : ℕ) : Tendsto (fun k => (b : ℝ) * mean x (b * L k)) atTop (𝓝 (b * t)) := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    have hi : Tendsto (fun n => b * L n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hb) hL
    exact tendsto_const_nhds.mul (hx.comp hi)
  have he := (hl (a + 1)).sub (hl a)
  simp only [Nat.cast_add_one, show ((a : ℝ) + 1) * t - a * t = t by ring] at he
  apply he.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with k hk
  exact (window_eq x hk a).symm

private theorem mean_difference {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    |mean x n - mean x m| ≤ ((n - m : ℕ) : ℝ) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans_le hmn)
  rw [le_div_iff₀ hn, mul_comm, ← abs_of_pos hn, ← abs_mul, mul_sub, mean_mul_length]
  have hs : ∑ j ∈ range n, x j =
      (m : ℝ) * mean x m + ∑ j ∈ range (n - m), x (m + j) := by
    rw [mean_mul_length, ← sum_range_add, Nat.add_sub_of_le hmn]
  have hlo : (0 : ℝ) ≤ ∑ j ∈ range (n - m), x (m + j) := sum_nonneg fun j _ => (hx _).1
  have hhi : ∑ j ∈ range (n - m), x (m + j) ≤ ((n - m : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range (n - m), (1 : ℝ) := sum_le_sum fun j _ => (hx _).2
      _ = _ := by simp
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hmem := mean_mem hx hm
  rw [hs, abs_le, Nat.cast_sub hmn]
  rw [Nat.cast_sub hmn] at hhi
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hmn') (sub_nonneg.mpr hmem.2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hmn') hmem.1]

theorem mean_tendsto_of_windows {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 0 < L ∧ ∀ a : ℕ, |window x L a - t| < ε) :
    Tendsto (mean x) atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L, hL, hw⟩ := h (ε/2) (by positivity)
  have hlim : Tendsto (fun n : ℕ => (L : ℝ) / n) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_one, mul_zero] using
      (tendsto_const_nhds (x := (L : ℝ))).mul
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop L,
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity))] with n hn he
  have hq : 0 < n / L := Nat.div_pos hn hL
  have hmn : n / L * L ≤ n := Nat.div_mul_le_self n L
  have hrem : n - n / L * L ≤ L := by
    have h' := Nat.mod_lt n hL
    have h'' := Nat.mod_add_div n L
    rw [mul_comm (n / L) L]
    omega
  have hw' : ∀ a, window x L a ∈ Set.Icc (t - ε/2) (t + ε/2) := by
    intro a
    obtain ⟨hl, hu⟩ := abs_lt.mp (hw a)
    exact ⟨by linarith, by linarith⟩
  have hm : |mean x (n / L * L) - t| ≤ ε/2 := by
    rw [mean_mul, abs_le]
    obtain ⟨hl, hu⟩ := mean_mem hw' hq
    exact ⟨by linarith, by linarith⟩
  change (L : ℝ) / n < ε/2 at he
  rw [Real.dist_eq]
  have hsmall : |mean x n - mean x (n / L * L)| < ε/2 :=
    (mean_difference hx (Nat.mul_pos hq hL) hmn).trans_lt <|
      lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hrem) (by positivity)) he
  exact (abs_sub_le (mean x n) (mean x (n / L * L)) t).trans_lt
    ((add_lt_add_of_lt_of_le hsmall hm).trans_eq (add_halves _))

/-- The states are all reachable, and reading a zero in the initial state
is a loop. Both are encoded directly in the prefix-state map. -/
structure DigitSystem (q : ℕ) (σ : Type*) where
  read : ℕ → σ
  step : σ → ℕ → σ
  output : σ → ℝ
  reachable : Function.Surjective read
  append : ∀ (a d : ℕ), d < q → read (a*q+d) = step (read a) d
  bounded : ∀ i, output i ∈ Set.Icc (0 : ℝ) 1

namespace DigitSystem
variable {q : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (D : DigitSystem q σ)

/-- The row-stochastic transition matrix of the digit system. -/
def transition : Matrix σ σ ℝ :=
  Matrix.of fun i j => mean (fun d => if D.step i d = j then 1 else 0) q

def stream : ℕ → ℝ := D.output ∘ D.read

theorem transition_apply (v : σ → ℝ) (i : σ) :
    (D.transition *ᵥ v) i = mean (fun d => v (D.step i d)) q := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [transition, Matrix.of_apply, mean, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  simp

theorem matrix_window (k a : ℕ) :
    ((D.transition ^ k) *ᵥ D.output) (D.read a) = window D.stream (q ^ k) a := by
  induction k generalizing a with
  | zero => simp [window, mean, stream]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, transition_apply, pow_succ']
    unfold window
    rw [mean_mul]
    unfold mean
    congr 1
    refine sum_congr rfl fun d hd => ?_
    change ((D.transition ^ k) *ᵥ D.output) (D.step (D.read a) d) = _
    rw [← D.append a d (mem_range.mp hd), ih]
    simp only [window, mean, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- The matrix test for any sequence of suffix lengths tending to infinity,
including `d*k`. This is a columnwise assertion and applies separately to
the symmetric, alternating, and other outputs. -/
theorem matrix_criterion (hq : 1 < q) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {t : ℝ} :
    Tendsto (mean D.stream) atTop (𝓝 t) ↔
      ∀ i : σ, Tendsto (fun j => ((D.transition ^ k j) *ᵥ D.output) i) atTop (𝓝 t) := by
  constructor
  · intro h i
    obtain ⟨a, rfl⟩ := D.reachable i
    simp_rw [D.matrix_window]
    exact window_tendsto_of_mean h ((tendsto_pow_atTop_atTop_of_one_lt hq).comp hk) a
  · intro h
    apply mean_tendsto_of_windows (x := D.stream) (fun i => D.bounded (D.read i))
    intro ε hε
    have hv : ∀ᶠ j in atTop, ∀ i : σ, |((D.transition ^ k j) *ᵥ D.output) i - t| < ε := by
      apply eventually_all.mpr
      intro i
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h i) ε hε
    obtain ⟨j, hj⟩ := hv.exists
    refine ⟨q ^ k j, pow_pos (by omega) _, ?_⟩
    intro a
    rw [← D.matrix_window]
    exact hj _

/-- Given the limiting transition matrix, the exact test is that the
corresponding output column be constant on all reachable states. -/
theorem matrix_limit_criterion (hq : 1 < q) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (L : Matrix σ σ ℝ)
    (hL : ∀ i j, Tendsto (fun n => (D.transition ^ k n) i j) atTop (𝓝 (L i j)))
    {t : ℝ} :
    Tendsto (mean D.stream) atTop (𝓝 t) ↔ ∀ i : σ, (L *ᵥ D.output) i = t := by
  have ht (i : σ) : Tendsto (fun n => ((D.transition ^ k n) *ᵥ D.output) i)
      atTop (𝓝 ((L *ᵥ D.output) i)) := by
    simp only [Matrix.mulVec_apply_eq_sum]
    exact tendsto_finsetSum Finset.univ (fun j _ => (hL i j).mul tendsto_const_nhds)
  rw [D.matrix_criterion hq hk]
  constructor
  · exact fun h i => tendsto_nhds_unique (ht i) (h i)
  · intro h i
    rw [← h i]
    exact ht i

end DigitSystem
end TaylorGalois.Frequency

end

/-! ## Periodic square classes and exceptional sets of density zero -/

open Filter Topology Finset
open scoped Classical

noncomputable section
namespace TaylorGalois.Frequency

/-- The exceptional degrees where the true square test and its model disagree. -/
def mismatch (D I : Set ℕ) : Set ℕ := {n | ¬ (n ∈ D ↔ n ∈ I)}

theorem intersection_error_le (B D I : Set ℕ) (N : ℕ) :
    |proportion (B ∩ D) N - proportion (B ∩ I) N| ≤ proportion (mismatch D I) N := by
  unfold proportion
  rw [← mean_sub, mean, mean, abs_mul,
    abs_of_nonneg (show 0 ≤ (N : ℝ)⁻¹ by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hb : i + 1 ∈ B <;> by_cases hd : i + 1 ∈ D <;> by_cases hi : i + 1 ∈ I <;>
    norm_num [digit, mismatch, hb, hd, hi]

/-- A density-zero exceptional set remains negligible upon intersecting
with any prescribed containment set. -/
theorem intersection_error (B : Set ℕ) {D I : Set ℕ}
    (he : Tendsto (proportion (mismatch D I)) atTop (𝓝 0)) :
    Tendsto (fun n => proportion (B ∩ D) n - proportion (B ∩ I) n) atTop (𝓝 0) := by
  have hneg := he.neg
  rw [neg_zero] at hneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg he
    (fun n => (abs_le.mp (intersection_error_le B D I n)).1)
    (fun n => (abs_le.mp (intersection_error_le B D I n)).2)

theorem tendsto_intersection {B D I : Set ℕ} {t : ℝ}
    (hb : Tendsto (proportion B) atTop (𝓝 1))
    (he : Tendsto (proportion (mismatch D I)) atTop (𝓝 0))
    (hi : Tendsto (proportion I) atTop (𝓝 t)) :
    Tendsto (proportion (B ∩ D)) atTop (𝓝 t) := by
  have he' : Tendsto (proportion (mismatch B Set.univ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hb
    rw [sub_self] at h
    have hm : mismatch B Set.univ = Bᶜ := by ext n; simp [mismatch]
    rw [hm]
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (proportion_compl B hn).symm
  have hu : Tendsto (proportion (I ∩ Set.univ)) atTop (𝓝 t) := by
    rw [Set.inter_univ]
    exact hi
  have hbi := tendsto_of_error (intersection_error I he') hu
  rw [Set.inter_comm I B] at hbi
  exact tendsto_of_error (intersection_error B he) hbi

/-- A union of `I.card` residue classes has density `I.card / q`. -/
theorem periodic_density {q : ℕ} (hq : 0 < q) (I : Finset ℕ) (hI : I ⊆ range q) :
    Tendsto (proportion {n | n % q ∈ I}) atTop (𝓝 (I.card / (q : ℝ))) := by
  let v : ℕ → ℝ := fun j => if j % q ∈ I then 1 else 0
  have hshift : ∑ j ∈ range q, v (j+1) = ∑ j ∈ range q, v j := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib, sum_range_sub]
    simp [v]
    exact sub_self _
  have hsum : ∑ j ∈ range q, v j = (I.card : ℝ) := by
    calc
      _ = ∑ j ∈ range q, (if j ∈ I then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun i hi => ?_
        simp [v, Nat.mod_eq_of_lt (mem_range.mp hi)]
      _ = _ := by rw [sum_boole (fun j => j ∈ I), filter_mem_eq_inter, inter_eq_right.mpr hI]
  apply mean_tendsto_of_windows (x := digit {n | n % q ∈ I}) (digit_mem _)
  intro ε hε
  refine ⟨q, hq, fun a => ?_⟩
  have hw : window (digit {n | n % q ∈ I}) q a = (I.card / (q : ℝ)) := by
    rw [window, mean, div_eq_inv_mul]
    congr 1
    refine Eq.trans ?_ (hshift.trans hsum)
    refine sum_congr rfl fun j _ => ?_
    have hm : a * q + j + 1 = (j + 1) + a * q := by omega
    have hm' : (a * q + j + 1) % q = (j + 1) % q := by
      rw [hm, Nat.add_mul_mod_self_right]
    by_cases hc : (j + 1) % q ∈ I <;> simp [digit, hm', v, hc]
  rw [hw, sub_self, abs_zero]
  exact hε

/-- The periodic-model conclusion in §7 once an arithmetic argument has
shown that the exceptional degrees have density zero. -/
theorem Classified.periodic {B D S A O : Set ℕ} (h : Classified B D S A O)
    {q : ℕ} (hq : 0 < q) (I : Finset ℕ) (hI : I ⊆ range q)
    (he : Tendsto (proportion (mismatch D {n | n % q ∈ I})) atTop (𝓝 0))
    (hb : Tendsto (proportion B) atTop (𝓝 1)) :
    Tendsto (triple S A O) atTop (𝓝 (1 - I.card / (q : ℝ), I.card / (q : ℝ), 0)) := by
  simpa only [sub_self] using h.tendsto hb
    (tendsto_intersection hb he (periodic_density hq I hI))

theorem Classified.alternating_zero {B D S A O : Set ℕ} (h : Classified B D S A O)
    (he : Tendsto (proportion D) atTop (𝓝 0)) :
    Tendsto (freq A) atTop (𝓝 0) := by
  have hm : mismatch D ∅ = D := by ext n; simp [mismatch]
  have h' := intersection_error (D := D) (I := ∅) B (by rw [hm]; exact he)
  have hz : ∀ n, proportion (∅ : Set ℕ) n = 0 := by simp [proportion, mean, digit]
  simp only [Set.inter_empty, hz, sub_zero] at h'
  exact tendsto_of_error h.alternating h'

end TaylorGalois.Frequency
