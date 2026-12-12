import TaylorGalois.CountFieldPeriod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# The leading coefficient of the exceptional count

The interval endpoint differs from its homogeneous square-root approximation
by a uniformly bounded amount. This file retains explicit bounds on all
three errors (endpoint, incomplete period, initial exclusions).
-/

open Finset
open scoped Classical
noncomputable section
namespace TaylorGalois.Binomial.CountField

variable {F : Type*} [Field F] [NumberField F]
  {a : ℤ} {b : ℕ} {k : ℕ × ℕ}

private theorem endpoint_aux {x z e A : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (he : 1 ≤ e) (hA : 0 ≤ A)
    (hu : e*x^2 ≤ e*z^2 + A) (hl : e*z^2 ≤ e*(x+1)^2 + A) :
    |x-z| ≤ A+2 := by
  have aux (u v : ℝ) (hv : 0 ≤ v) (h : e*u^2 ≤ e*v^2 + A) : u ≤ v+A+1 := by
    by_contra! h'
    have h1 : v^2 + A < u^2 := by
      nlinarith [mul_nonneg hv hA]
    have h2 := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (show v^2 ≤ u^2 by linarith))
    linarith
  rw [abs_le]
  constructor
  · linarith [aux z (x+1) (by positivity) hl]
  · linarith [aux x z hz hu]

theorem radius_approx (a : ℤ) (b : ℕ) {e : ℕ} (he : 0 < e) (X : ℕ) :
    |(radius e (a+b*(X:ℤ)) : ℝ) - (√b / √e) * √X| ≤ |(a:ℝ)| + 2 := by
  let R := radius e (a+b*(X:ℤ))
  have upper : (e:ℤ)*(R:ℤ)^2 ≤ b*(X:ℤ)+|a| := by
    rcases Nat.eq_zero_or_pos R with h|h
    · rw [h]
      simp only [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      positivity
    · exact ((le_radius he h).mp (show R ≤ radius e (a+b*(X:ℤ)) by rfl)).trans
        (by linarith [le_abs_self a])
  have lower : b*(X:ℤ) ≤ (e:ℤ)*((R:ℤ)+1)^2 + |a| := by
    have h : ¬ ((e:ℤ)*((R+1:ℕ):ℤ)^2 ≤ a+b*(X:ℤ)) :=
      mt (le_radius he (Nat.succ_pos R)).mpr (Nat.not_succ_le_self R)
    push_cast at h
    linarith [neg_le_abs a]
  have hz : (e:ℝ) * (√b / √e * √X)^2 = (b:ℝ)*X := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
  apply endpoint_aux (by positivity) (by positivity)
    (show (1:ℝ) ≤ e by exact_mod_cast he) (abs_nonneg _)
  · rw [hz]
    exact_mod_cast upper
  · rw [hz]
    exact_mod_cast lower

private theorem complete_period_error {m : ℕ} (hm : 0 < m) (P : ℕ → Prop)
    (N R L : ℕ)
    (h : N + count P (min L R) = R/m * count P m + count P (R%m)) :
    |(N:ℝ) - count P m / (m:ℝ) * R| ≤ (m:ℝ)+L := by
  have hr : (R:ℝ) = (m:ℝ)*((R/m:ℕ):ℝ) + ((R%m:ℕ):ℝ) := by
    exact_mod_cast (Nat.div_add_mod R m).symm
  have hc : (N:ℝ) + count P (min L R) =
      ((R/m:ℕ):ℝ)*count P m + count P (R%m) := by exact_mod_cast h
  have ht : (count P m : ℝ) / m ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast count_le P m
  have hh : (count P m : ℝ) / m * R =
      ((R/m:ℕ):ℝ)*count P m + (count P m : ℝ) / m * ((R%m:ℕ):ℝ) := by
    nth_rw 1 [hr]
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm]
  have h1 : (count P (min L R) : ℝ) ≤ L := by
    exact_mod_cast (count_le P (min L R)).trans (min_le_left _ _)
  have h2 : (count P (R%m) : ℝ) ≤ m := by
    exact_mod_cast (count_le P _).trans (Nat.mod_lt R hm).le
  have h3 : (count P m : ℝ) / m * ((R%m:ℕ):ℝ) ≤ m := by
    have h4 : (((R%m):ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt R hm).le
    exact (mul_le_of_le_one_left (by positivity) ht).trans h4
  have h4 : 0 ≤ (count P m : ℝ) / m * ((R%m:ℕ):ℝ) := by positivity
  rw [hh, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (count P (R%m)),
    Nat.cast_nonneg (α := ℝ) (count P (min L R)), Nat.cast_nonneg (α := ℝ) L]

/-- The contribution of one signed class to the coefficient of `√X`. -/
def term (a : ℤ) (b : ℕ) (k : ℕ × ℕ) : ℝ :=
  count (congruence a b k) (4*b) / (4 * √b * √k.2)

/-- The leading constant from §4.6 with the summation reindexed by the
positive squarefree parts and by half the degree residue. -/
def constant (F : Type*) [Field F] [NumberField F] (a : ℤ) (b : ℕ) : ℝ :=
  ∑ k ∈ classes F a, term a b k

theorem constant_nonneg (F : Type*) [Field F] [NumberField F] (a : ℤ) (b : ℕ) :
    0 ≤ constant F a b := by
  refine sum_nonneg fun k _ => ?_
  unfold term
  positivity

theorem pattern_error (a : ℤ) (hb : 0 < b) (hj : k.1 ≤ 1) (he : 0 < k.2) (X : ℕ) :
    |(count (pattern a b k) X : ℝ) - term a b k * √X| ≤
      4*(b:ℝ) + radius k.2 (a+b-1) + (|(a:ℝ)| + 2) := by
  let m := 4*b
  let L := radius k.2 (a+b-1)
  let R := radius k.2 (a+b*(X:ℤ))
  let P := congruence a b k
  let q := (count P m : ℝ) / m
  have hm : 0 < m := by unfold m; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := by
    rw [show q = (count P m : ℝ)/m from rfl, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast count_le P m
  have ht : term a b k * √X = q * (√b / √k.2 * √X) := by
    unfold term q P m
    push_cast
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hc := complete_period_error hm P _ R L (count_pattern_period a hb hj he X)
  rw [ht]
  refine (abs_sub_le _ (q*R) _).trans (add_le_add ?_ ?_)
  · simpa only [q,m, Nat.cast_mul, Nat.cast_ofNat] using hc
  · rw [← mul_sub, abs_mul, abs_of_nonneg hq]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq').trans (radius_approx a b he X)

/-- A uniform bounded error in the square-root count, including small cutoffs. -/
def SqrtCount (P : ℕ → Prop) (c : ℝ) : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, |(count P X : ℝ) - c*√X| ≤ C

theorem sqrtCount_test (F : Type*) [Field F] [NumberField F] (ha : a ≠ 0) (hb : 0 < b) :
    SqrtCount (test F a b) (constant F a b) := by
  refine ⟨∑ k ∈ classes F a,
    (4*(b:ℝ) + radius k.2 (a+b-1) + (|(a:ℝ)| + 2)), fun X => ?_⟩
  rw [count_test F ha, Nat.cast_sum, constant, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have h := mem_classes.mp hk
  exact pattern_error a hb h.2.1 (Nat.pos_of_ne_zero h.2.2.1.ne_zero) X

end TaylorGalois.Binomial.CountField
