import TaylorGalois.RandomIntervalDegreeMean

/-!
# Uniform harmonic mass of nonmultiples in an interval

Pair an r-multiple k with its predecessor k-1. The predecessor is not an
r-multiple for r≥2, and has at least as much reciprocal weight. Only the
left endpoint can leave the selected interval, costing at most one.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Finset Filter
open scoped BigOperators Classical Topology

theorem interval_nonmultiples_mean_lower (a m : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    (selectedDegreeMean m (fun k => a ≤ k)-1)/2 ≤
      selectedDegreeMean m (fun k => a ≤ k ∧ ¬r ∣ k) := by
  let S := (Icc 1 m).filter (fun k => a ≤ k)
  let A := S.filter (fun k => r ∣ k)
  let B := S.filter (fun k => ¬r ∣ k)
  have hA (k : ℕ) (hk : k ∈ A) : 2 ≤ k ∧ a ≤ k ∧ k ≤ m ∧ r ∣ k := by
    obtain ⟨hS,hdiv⟩ := mem_filter.mp hk
    obtain ⟨hI,ha⟩ := mem_filter.mp hS
    have hkpos := (mem_Icc.mp hI).1
    have hrk := Nat.le_of_dvd (by omega : 0 < k) hdiv
    exact ⟨hr.trans hrk,ha,(mem_Icc.mp hI).2,hdiv⟩
  have hpred (k : ℕ) (hk : k ∈ A.erase a) : k-1 ∈ B := by
    obtain ⟨hne,hkA⟩ := mem_erase.mp hk
    obtain ⟨hk2,hak,hkm,hdiv⟩ := hA k hkA
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,?_⟩
    intro hprev
    have h1 : r ∣ 1 := by
      convert Nat.dvd_sub hdiv hprev using 1 <;> omega
    have hh := Nat.le_of_dvd (by decide : 0 < 1) h1
    omega
  have hinj : ∀ k ∈ A.erase a, ∀ l ∈ A.erase a, k-1 = l-1 → k=l := by
    intro k hk l hl he
    have hkk := (hA k (mem_of_mem_erase hk)).1
    have hll := (hA l (mem_of_mem_erase hl)).1
    omega
  have hsum : (∑ k ∈ A.erase a, 1/(k : ℝ)) ≤ ∑ k ∈ B, 1/(k : ℝ) := by
    calc
      _ ≤ ∑ k ∈ A.erase a, 1/((k-1 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro k hk
        have hk2 := (hA k (mem_of_mem_erase hk)).1
        exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < k-1))
          (by exact_mod_cast Nat.sub_le k 1)
      _ = ∑ k ∈ (A.erase a).image (fun k : ℕ => (k-1 : ℕ)), 1/(k : ℝ) := by
        rw [sum_image hinj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (by rintro k hk; obtain ⟨l,hl,rfl⟩ := mem_image.mp hk; exact hpred l hl)
        (fun k _ _ => by positivity)
  have hsumA : (∑ k ∈ A, 1/(k : ℝ)) ≤ (∑ k ∈ B, 1/(k : ℝ))+1 := by
    by_cases ha : a ∈ A
    · have ha2 := (hA a ha).1
      have hrec : 1/(a : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < a))).mpr
        (by exact_mod_cast (by omega : 1 ≤ a))
      rw [← sum_erase_add A _ ha]
      exact add_le_add hsum hrec
    · rw [erase_eq_of_notMem ha] at hsum
      exact hsum.trans (le_add_of_nonneg_right (by norm_num))
  have hsplit := sum_filter_add_sum_filter_not S (fun k => r ∣ k) (fun k => 1/(k : ℝ))
  have hI : (∑ k ∈ S, 1/(k : ℝ)) = selectedDegreeMean m (fun k => a ≤ k) := by
    rw [sum_filter]
    unfold selectedDegreeMean
    apply sum_congr rfl
    intro k _
    by_cases hk : a ≤ k <;> simp [hk]
  have hB : (∑ k ∈ B, 1/(k : ℝ)) = selectedDegreeMean m (fun k => a ≤ k ∧ ¬r ∣ k) := by
    simp only [B,S,sum_filter,selectedDegreeMean]
    apply sum_congr rfl
    intro k _
    by_cases ha : a ≤ k <;> by_cases hd : r ∣ k <;> simp [ha,hd]
  change (∑ k ∈ A, 1/(k : ℝ))+(∑ k ∈ B, 1/(k : ℝ)) = ∑ k ∈ S, 1/(k : ℝ) at hsplit
  rw [hI] at hsplit
  rw [hB] at hsplit hsumA
  linarith only [hsplit,hsumA]

/-- One onset works for every divisor r≥2. The interval starts at
n^(1-2α), leaving a quarter of α log n as nonmultiple harmonic mass. -/
theorem eventually_interval_nonmultiples_lower {α : ℝ} (hα : 0 < α) (hα1 : 2*α ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      (α/4)*Real.log n ≤ selectedDegreeMean (logPartCutoff n)
        (fun k => partIntervalStart n (2*α) ≤ k ∧ ¬r ∣ k) := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [eventually_interval_degreeMean_lower (by positivity : 0 < 2*α) hα1,
    hlog.eventually_ge_atTop (2/α)] with n hn hlarge r hr
  dsimp only [Function.comp_apply] at hlarge
  have hl := (div_le_iff₀ hα).mp hlarge
  have hm := interval_nonmultiples_mean_lower (partIntervalStart n (2*α)) (logPartCutoff n) hr
  nlinarith only [hn,hl,hm]

end TaylorGalois.RandomPolynomial
