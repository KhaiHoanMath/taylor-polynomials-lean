import TaylorGalois.EffectiveMain
import TaylorGalois.EffectiveLabels
import TaylorGalois.PrescribeFrequency

/-!
# Frequency prescriptions by algorithms on rational sequences

The output in each construction is an exact coefficient program. The
conclusions hold simultaneously after every finite base change. The last
two theorems give both directions of the switching arguments of §7 as
uniform transformations of Boolean streams.
-/

namespace TaylorGalois.Prescription.Effective
open Frequency Specialization Filter Topology

/-- Realize a label stream, omitting the two initial degrees and using
constant unit bounds. -/
def realizeLabels (x : ℕ → Bool) : ℕ → ℚ :=
  coefficientsQ (fun n => decide (3 ≤ n) && x n) (fun _ _ => 1)
    ⟨fun _ => 1, by intros; simp, by intros; norm_num⟩

theorem realizeLabels_spec (x : ℕ → Bool) :
    GaloisRealization (labels x) (fun _ => 1) (realizeLabels x) := by
  have h := coefficients_spec (ε := fun _ => 1) (fun n => decide (3 ≤ n) && x n)
    (fun _ _ => 1) (by intros; simp) (by intros; norm_num)
  have he : labels x = {n | (decide (3 ≤ n) && x n) = true} := by ext; simp [labels]
  rw [he]
  exact h

variable (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]

/-- Every limit of rational approximations in [0,1] is attained, with no
rate of convergence required of the input approximation. -/
theorem effective_limit {q : ℕ → ℚ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 t)) :
    Tendsto (frequencies (realizeLabels (singleLabels q)) F) atTop (𝓝 (t,0,1-t)) :=
  (realizeLabels_spec _).frequency_limit F (singleLabels_limit ht h)

/-- The limit set can itself be prescribed by two rational sequences. -/
theorem effective_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {p q : ℕ → ℚ} (hp : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 a))
    (hq : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 b)) (z : ℝ × ℝ × ℝ) :
    MapClusterPt z atTop (frequencies (realizeLabels (intervalLabels p q)) F) ↔
      ∃ t ∈ Set.Icc a b, z = (t,0,1-t) := by
  rw [frequencies,((realizeLabels_spec _).prescribed F).cluster_iff]
  simp only [intervalLabels_cluster ha hab hb hp hq]

def Convergent (a : ℕ → ℚ) : Prop := ∃ z, Tendsto (frequencies a F) atTop (𝓝 z)

def OtherEndpoint (a : ℕ → ℚ) : Prop :=
  Tendsto (freq (otherAt a F)) atTop (𝓝 0) ∨ Tendsto (freq (otherAt a F)) atTop (𝓝 1)

theorem convergence_iff (x : ℕ → Bool) :
    Convergent F (realizeLabels x) ↔ Converges x := by
  have h := (realizeLabels_spec x).prescribed F
  constructor
  · rintro ⟨z,hz⟩
    have he := tendsto_freq_sub_of_eventuallyEq
      (S := labels x) (T := symmetricAt (realizeLabels x) F) (h.mono fun _ hn => hn.1.symm)
    exact ⟨z.1,tendsto_of_error he hz.fst_nhds⟩
  · rintro ⟨t,ht⟩
    exact ⟨_,h.tendsto ht⟩

theorem otherEndpoint_iff (x : ℕ → Bool) :
    OtherEndpoint F (realizeLabels x) ↔ Endpoint x := by
  have h := ((realizeLabels_spec x).prescribed F).classified
  have he : proportion (labels x) = freq (labels x) := by
    have hsub : labels x ⊆ Set.Ici 3 := fun _ hn => hn.1
    rw [freq,Set.inter_eq_self_of_subset_left hsub,proportion]
  rw [OtherEndpoint,h.other_iff,h.other_iff,he,sub_zero,sub_self,or_comm]
  rfl

/-- Reversing the test switches convergence and nonconvergence. -/
theorem convergence_switch (test : ℕ → Bool) :
    (Convergent F (realizeLabels (switch test oscillating full)) ↔ ∃ n, test n = true) ∧
    (Convergent F (realizeLabels (switch test full oscillating)) ↔ ¬ ∃ n, test n = true) :=
  ⟨(convergence_iff F _).trans (converges_switch_iff test),
   (convergence_iff F _).trans (converges_reverse_iff test)⟩

/-- Both programs have convergent triples. The endpoint test detects the
existence, respectively nonexistence, of a successful input. -/
theorem other_switch (test : ℕ → Bool) :
    let a := realizeLabels (switch test half full)
    let b := realizeLabels (switch test full half)
    Convergent F a ∧ Convergent F b ∧
    (OtherEndpoint F a ↔ ∃ n, test n = true) ∧ (OtherEndpoint F b ↔ ¬ ∃ n, test n = true) :=
  ⟨(convergence_iff F _).mpr (endpoint_switch_iff test).1,
   (convergence_iff F _).mpr (endpoint_reverse_iff test).1,
   (otherEndpoint_iff F _).trans (endpoint_switch_iff test).2,
   (otherEndpoint_iff F _).trans (endpoint_reverse_iff test).2⟩

end TaylorGalois.Prescription.Effective
