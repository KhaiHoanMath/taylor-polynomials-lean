import TaylorGalois.FactorialSecondDeletion
import TaylorGalois.FactorialSecondFrequency

/-!
# Eventual irreducibility of shifted sections with step at least three

The additive prime-factor theorem bounds all possible factor degrees.
In expanded degree at least three, deleting the exceptional terms for
primes at most `k+1` then bounds the endpoint itself. Thus steps at least
three have only finitely many reducible degrees, uniformly over bounded
coefficient rows.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Filter Topology Frequency Central
open scoped Classical

variable {m n B : ℕ} {b : ℕ → ℤ}

theorem second_factor_block_bound (hb : Bounded B b) (hm : 0 < m)
    {g : ℚ[X]} (hg : g ∣ sectionPoly m 1 n b) (hk : 0 < g.natDegree)
    (hK : 3 ≤ m*g.natDegree) :
    m*n+1-m*g.natDegree+1 ≤ (b n).natAbs*(m*g.natDegree-1).factorial := by
  have hc0 := sectionPoly_coeff_ne (m := m) (s := 1) (n := n) hb.nonzero (Nat.zero_le n)
  have hf : sectionPoly m 1 n b ≠ 0 := fun h => hc0 (by simp [h])
  have hgn : g.natDegree ≤ n := by
    simpa only [sectionPoly_degree hb.nonzero] using natDegree_le_of_dvd hg hf
  apply Factorial.shifted_block_bound hK
    ((Nat.mul_le_mul_left m hgn).trans (Nat.le_add_right _ _))
    (Int.natAbs_pos.mpr (hb.nonzero n))
  intro p r hp hpk hpr
  exact factor_tail_prime_power_dvd hp hm hb.constant (hb.nonzero n) hg hk hpk hpr

/-- For every step at least three and every fixed multiplier bound,
all sufficiently large shifted sections are irreducible. -/
theorem second_bounded_eventually_irreducible (hm : 3 ≤ m)
    (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    ∀ᶠ n : ℕ in atTop, Irreducible (sectionPoly m 1 n (b n)) := by
  have hm0 : 0 < m := by omega
  let M := m*(4*(1+B)+300)
  filter_upwards [general_reducible_eventually_bounded_factor (s := 1) hm0 b
      (fun n => (hb n).constant) (fun n => (hb n).nonzero n) (fun n => (hb n).bound n),
    eventually_ge_atTop (B*M.factorial+M+1)] with n hfac hn
  by_contra hi
  obtain ⟨g,hg,hk,hM⟩ := hfac hi
  have hK : 3 ≤ m*g.natDegree := hm.trans (Nat.le_mul_of_pos_right m hk)
  have hKM : m*g.natDegree ≤ M := Nat.mul_le_mul_left m hM
  have H := second_factor_block_bound (hb n) hm0 hg hk hK
  have hprod : (b n n).natAbs*(m*g.natDegree-1).factorial ≤ B*M.factorial :=
    Nat.mul_le_mul ((hb n).bound n) (Nat.factorial_le (by omega))
  have hnn : n ≤ m*n+1 := (Nat.le_mul_of_pos_left n hm0).trans (Nat.le_add_right _ _)
  omega

/-- For steps at least three, the shifted family eventually contains the
alternating group over every fixed number field, without exceptional degrees. -/
theorem second_bounded_eventually_alternating (F : Type*) [Field F] [NumberField F]
    (hm : 3 ≤ m) (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    ∀ᶠ n : ℕ in atTop,
      alt ((sectionPoly m 1 n (b n)).map (algebraMap ℚ F)) ≤
        image ((sectionPoly m 1 n (b n)).map (algebraMap ℚ F)) := by
  filter_upwards [second_bounded_eventually_irreducible hm b hb,
    second_eventually_alternating_of_irreducible (m := m) F (by omega) b hb] with n hi ha
  exact ha hi

/-- The other label is eventually absent for steps at least three. -/
theorem second_bounded_eventually_not_other (F : Type*) [Field F] [NumberField F]
    (hm : 3 ≤ m) (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    ∀ᶠ n : ℕ in atTop, n ∉ Means.O (fun n =>
      (sectionPoly m 1 n (b n)).map (algebraMap ℚ F)) := by
  filter_upwards [second_bounded_eventually_irreducible hm b hb,
    second_bounded_eventually_alternating F hm b hb,eventually_gt_atTop 0] with n hi ha hn
  let f := (sectionPoly m 1 n (b n)).map (algebraMap ℚ F)
  have hs : f.Separable := hi.separable.map
  have hd : 0 < f.natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective,sectionPoly_degree (hb n).nonzero]
    exact hn
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have H := Sign.galois_image_of_alternating_containment (E := f.SplittingField) f hs hd ha
  change ¬¬(Means.symmetric f ∨ Means.alternating f)
  apply not_not.mpr
  by_cases he : IsSquare f.discr
  · exact Or.inr ⟨hs,H.1 he⟩
  · exact Or.inl ⟨hs,H.2 he⟩

end TaylorGalois.Mittag
