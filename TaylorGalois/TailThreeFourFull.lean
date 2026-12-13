import TaylorGalois.TailElevenFourSymmetric
import TaylorGalois.TailThreeFourSymmetric
import TaylorGalois.TailThreeFourQuadratic
import TaylorGalois.TailFrequencies

/-!
# Complete multiplier-three, index-four classification

Every even degree at least two has full symmetric group. Every odd
degree at least three is reducible. The resulting frequency triple is
one half, zero, one half.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial Filter Topology Frequency

theorem positive_three_four_symmetric {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    Means.symmetric (positive 3 4 n) := by
  by_cases h2 : n = 2
  · subst n
    exact positive_three_four_two_symmetric
  have hn4 : 4 ≤ n := by rw [Nat.even_iff] at he; omega
  by_cases hA : 3 ∣ n+1
  · have h3 : ¬3 ∣ n := by
      rintro ⟨a,ha⟩
      obtain ⟨b,hb⟩ := hA
      omega
    have hn8 : 8 ≤ n := by
      rw [Nat.even_iff] at he
      rw [Nat.dvd_iff_mod_eq_zero] at hA
      omega
    exact positive_three_four_symmetric_of_degree_not_dvd hn8 he h3
  · exact positive_three_four_symmetric_of_three_not_dvd hn4 he hA

theorem positive_three_four_degree (n : ℕ) : (positive 3 4 n).natDegree = n := by
  apply Prescription.degree_segment
  simp only [coefficients]
  split_ifs <;> norm_num

theorem positive_three_four_odd_reducible {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    ¬ Irreducible (positive 3 4 n) := by
  by_cases h3 : n = 3
  · subst n
    intro hi
    apply hi.not_isRoot_of_natDegree_ne_one (by rw [positive_three_four_degree]; decide)
      (x := (-1 : ℚ))
    norm_num [IsRoot.def,positive,sectionPoly,Prescription.trunc,Prescription.segment,
      coefficients,Finset.sum_range_succ,← C_mul_X_pow_eq_monomial]
  · intro hi
    exact (Nat.not_even_iff_odd.mpr ho) ((positive_three_iff (by omega)).mp hi)

theorem positive_three_four_symmetric_iff {n : ℕ} (hn : 2 ≤ n) :
    Means.symmetric (positive 3 4 n) ↔ Even n := by
  classical
  refine ⟨fun hs => ?_, positive_three_four_symmetric hn⟩
  let q := positive 3 4 n
  let : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) :=
    ⟨SplittingField.splits q⟩
  have hi : Irreducible q := by
    apply irreducible_of_gal_range_pretransitive (E := q.SplittingField) q hs.1
      (by rw [positive_three_four_degree]; omega)
    have ht : (Gal.galActionHom q q.SplittingField).range = ⊤ := hs.2
    rw [ht]
    constructor
    intro x y
    exact ⟨⟨Equiv.swap x y,by trivial⟩,Equiv.swap_apply_left x y⟩
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hn3 : 3 ≤ n := by rw [Nat.odd_iff] at ho; omega
  exact positive_three_four_odd_reducible hn3 ho hi

theorem positive_three_four_frequency :
    Tendsto (triple (Means.S (positive 3 4)) (Means.A (positive 3 4))
      (Means.O (positive 3 4))) atTop (𝓝 ((1/2 : ℝ),0,(1/2 : ℝ))) := by
  have h := positive_frequency (N := 3) (by decide : 0 < (4 : ℕ)) (by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn hc
    apply positive_three_four_symmetric hn
    have ho := Nat.coprime_two_left.mp (hc.of_dvd_left (by decide : 2 ∣ 4))
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff]
    omega)
  norm_num [show Nat.totient 4 = 2 from by decide] at h ⊢
  exact h

end TaylorGalois.Tail
