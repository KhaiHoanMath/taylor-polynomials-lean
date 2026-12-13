import TaylorGalois.RandomCertifiedDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Transfer to sublinear excess beyond half the degree

The actual discrepancy is monotone in its denominator-degree cutoff. The
proved linear range therefore includes every cutoff `n/2 + ceil(n^θ)` with
`θ < 1`, and retains every inverse-polynomial decay rate.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Filter Finset
open scoped Topology BigOperators Classical

theorem jointBoundedDiscrepancy_mono {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (p : Fin L → ℝ) (n : ℕ) :
    Monotone (jointBoundedDiscrepancy q p n) := by
  intro m M hm
  let e : (I → Fin (m+1)) → (I → Fin (M+1)) := fun d i =>
    ⟨(d i).val, (d i).isLt.trans_le (Nat.add_le_add_right hm 1)⟩
  have hi : Function.Injective e := by
    intro a b hab
    funext i
    exact Fin.ext (congrArg (fun d => (d i).val) hab)
  unfold jointBoundedDiscrepancy
  calc
    _ = ∑ d ∈ (univ : Finset (I → Fin (m+1))).image e,
        jointUnitDegreeDiscrepancy q p n (fun i => (d i).val) := by
      rw [sum_image (fun a _ b _ hab => hi hab)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => jointUnitDegreeDiscrepancy_nonneg q p n _)

theorem discrepancy_rapid_of_eventually_le {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (p : Fin L → ℝ)
    {m M : ℕ → ℕ} (hm : ∀ᶠ n in atTop, m n ≤ M n) (k : ℕ)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^k * jointBoundedDiscrepancy q p n (M n))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * jointBoundedDiscrepancy q p n (m n))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n =>
      mul_nonneg (by positivity) (jointBoundedDiscrepancy_nonneg q p n (m n))
  · filter_upwards [hm] with n hn
    exact mul_le_mul_of_nonneg_left (jointBoundedDiscrepancy_mono q p n hn)
      (by positivity)

theorem eventually_ceil_rpow_le_linear_slack {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ n : ℕ in atTop, ⌈(n:ℝ)^θ⌉₊ ≤ n/2000 := by
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(θ-1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1-θ)).comp
        tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4000)),
    eventually_ge_atTop 4000] with n hn hlarge
  have hnpos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hlarge' : (4000:ℝ)≤n := by exact_mod_cast hlarge
  have hquot : (n:ℝ)^(θ-1) = (n:ℝ)^θ/(n:ℝ) := by
    rw [Real.rpow_sub hnpos,Real.rpow_one]
  rw [hquot] at hn
  have hsmall := (div_lt_iff₀ hnpos).mp hn
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) θ)
  apply (Nat.le_div_iff_mul_le (by decide : 0<2000)).mpr
  have hcast : (⌈(n:ℝ)^θ⌉₊:ℝ)*2000 ≤ n := by nlinarith
  exact_mod_cast hcast

/-- The reference's sublinear-excess range follows from the proved linear range. -/
theorem positive_law_fourPrime_sublinear_discrepancy_rapid {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) {θ : ℝ} (hθ : θ < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k *
      jointBoundedDiscrepancy q p n (n/2+⌈(n:ℝ)^θ⌉₊)) atTop (𝓝 0) := by
  apply discrepancy_rapid_of_eventually_le q p
    (M := fun n => n/2+n/2000) _ k
    (positive_law_fourPrime_linear_discrepancy_rapid q hc hprod hL hp hs h k)
  filter_upwards [eventually_ceil_rpow_le_linear_slack hθ] with n hn
  exact Nat.add_le_add_left hn _

theorem uniform_law_sublinear_discrepancy_rapid {L : ℕ} (hL : 35 ≤ L)
    {θ : ℝ} (hθ : θ < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k *
      jointBoundedDiscrepancy certifiedPrimes (fun _ : Fin L => (L:ℝ)⁻¹)
        n (n/2+⌈(n:ℝ)^θ⌉₊)) atTop (𝓝 0) := by
  apply discrepancy_rapid_of_eventually_le certifiedPrimes _
    (M := fun n => n/2+n/2000) _ k
    (uniform_law_linear_discrepancy_rapid hL k)
  filter_upwards [eventually_ceil_rpow_le_linear_slack hθ] with n hn
  exact Nat.add_le_add_left hn _

/-- One certified positive law works simultaneously for every sublinear
excess and every inverse-polynomial decay rate. -/
theorem exists_positive_law_sublinear_discrepancy {L : ℕ} (hL : 26 ≤ L) :
    ∃ p : Fin L → ℝ, (∀ a, 0 < p a) ∧ (∑ a, p a = 1) ∧
      ∀ (θ : ℝ), θ < 1 → ∀ k : ℕ,
        Tendsto (fun n : ℕ => (n:ℝ)^k *
          jointBoundedDiscrepancy certifiedPrimes p n
            (n/2+⌈(n:ℝ)^θ⌉₊)) atTop (𝓝 0) := by
  obtain ⟨p,hp,hs,h,_⟩ := exists_positive_law_linear_discrepancy hL
  refine ⟨p,hp,hs,?_⟩
  intro θ hθ k
  apply discrepancy_rapid_of_eventually_le certifiedPrimes p
    (M := fun n => n/2+n/2000) _ k (h k)
  filter_upwards [eventually_ceil_rpow_le_linear_slack hθ] with n hn
  exact Nat.add_le_add_left hn _

end TaylorGalois.RandomPolynomial
