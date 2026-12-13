import TaylorGalois.SieveWeights

/-!
# A finite weighted sum over multiples

Suppose the mass of f on multiples of every k is A/k with error at
most E. The quadratic weight costs at most A times its mass, plus
z^6 E. In particular no average over prime progressions is required.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace TaylorGalois.Sieve.Weight
noncomputable section

def progression (N k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 N, if k ∣ i then f i else 0

theorem multiples (N : ℕ) {k : ℕ} (hk : 0 < k) (f : ℕ → ℝ) :
    progression N k f = ∑ x ∈ Icc 1 (N/k), f (k*x) := by
  rw [progression, ← sum_filter]
  symm
  apply sum_bij' (fun x _ => k*x) (fun y _ => y/k)
  · intro x hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hl,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp hu⟩, dvd_mul_right _ _⟩
  · intro y hy
    obtain ⟨h,hd⟩ := mem_filter.mp hy
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hk).mpr (by simpa using Nat.le_of_dvd hl hd),
      Nat.div_le_div_right hu⟩
  · exact fun x _ => Nat.mul_div_cancel_left _ hk
  · exact fun y hy => Nat.mul_div_cancel' (mem_filter.mp hy).2
  · exact fun _ _ => rfl

private theorem twice {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (b : ι → ℕ → ℝ) (a : κ → ℕ → ℝ) (f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Icc 1 N, (∑ r ∈ s, b r i) * (∑ q ∈ t, a q i) * f i) =
      ∑ r ∈ s, ∑ q ∈ t, ∑ i ∈ Icc 1 N, b r i * a q i * f i := by
  simp_rw [sum_mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem block {q r z N : ℕ} (hq : q ∈ Icc 1 z) (hr : r ∈ Icc 1 z)
    {A E : ℝ} (hE : 0 ≤ E) {f : ℕ → ℝ}
    (h : ∀ k > 0, |progression N k f - A / k| ≤ E) :
    |(∑ i ∈ Icc 1 N, kernel r i * kernel q i * f i) -
      A * (if r = q then (q.totient : ℝ) else 0)| ≤ (z:ℝ)^4 * E := by
  obtain ⟨lq,uq⟩ := mem_Icc.mp hq
  obtain ⟨lr,ur⟩ := mem_Icc.mp hr
  have aux {b a : ℕ} (hb : b ∈ r.divisors) (ha : a ∈ q.divisors) :
      |(∑ i ∈ Icc 1 N, (if b ∣ i then coeff r b else 0) *
        (if a ∣ i then coeff q a else 0) * f i) -
        A * (coeff r b * coeff q a / Nat.lcm b a)| ≤ (z:ℝ)^2 * E := by
    have he : (∑ i ∈ Icc 1 N, (if b ∣ i then coeff r b else 0) *
        (if a ∣ i then coeff q a else 0) * f i) =
        coeff r b * coeff q a * progression N (Nat.lcm b a) f := by
      rw [progression, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases h₁ : b ∣ i <;> by_cases h₂ : a ∣ i <;> simp [Nat.lcm_dvd_iff,h₁,h₂]
    rw [he, show A * (coeff r b * coeff q a / Nat.lcm b a) =
      coeff r b * coeff q a * (A / Nat.lcm b a) by ring, ← mul_sub, abs_mul, abs_mul, sq]
    exact mul_le_mul (mul_le_mul
        ((coeff_bound hb).trans (by exact_mod_cast ur))
        ((coeff_bound ha).trans (by exact_mod_cast uq)) (abs_nonneg _) (by positivity))
      (h _ (Nat.lcm_pos (Nat.pos_of_mem_divisors hb) (Nat.pos_of_mem_divisors ha)))
      (abs_nonneg _) (by positivity)
  unfold kernel
  rw [twice _ _ (fun b i => if b ∣ i then coeff r b else 0)
    (fun a i => if a ∣ i then coeff q a else 0), ← orthogonality lq lr]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ r.divisors, ∑ _a ∈ q.divisors, (z : ℝ)^2 * E :=
      sum_le_sum fun _ hb => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ ha => aux hb ha)
    _ ≤ (z:ℝ) * (z * ((z:ℝ)^2 * E)) := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
      · exact (Nat.card_divisors_le_self r).trans ur
      · exact (Nat.card_divisors_le_self q).trans uq
    _ = _ := by ring

/-- Majorize the weighted sum using a common bound on the discrepancies
for multiples. The main term comes only from equal Ramanujan indices. -/
theorem upper (z : ℕ) {N : ℕ} {f : ℕ → ℝ} {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : ∀ k > 0, |progression N k f - A / k| ≤ E) :
    (∑ i ∈ Icc 1 N, weight z i ^ 2 * f i) ≤ A * mass z + (z:ℝ)^6 * E := by
  let c (q : ℕ) : ℝ := (μ q : ℝ) / q
  have hc (q) (hq : q ∈ Icc 1 z) : |c q| ≤ 1 := by
    have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
    unfold c
    rw [abs_div, Nat.abs_cast, div_le_iff₀ (by linarith : (0:ℝ) < q),
      one_mul]
    exact (mu_bound q).trans hq'
  let g (q i : ℕ) := c q * kernel q i
  have aux (r) (hr : r ∈ Icc 1 z) (q) (hq : q ∈ Icc 1 z) :
      (∑ i ∈ Icc 1 N, g r i * g q i * f i) ≤
      (if r = q then A * ((μ r : ℝ)^2 / r) else 0) + (z:ℝ)^4 * E := by
    have he : (∑ i ∈ Icc 1 N, g r i * g q i * f i) =
        c r * c q * (∑ i ∈ Icc 1 N, kernel r i * kernel q i * f i) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by unfold g; ring
    rw [he]
    have hle : |c r * c q| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hc r hr) (abs_nonneg _) (hc q hq)
    have h' := block hq hr hE h
    have H := mul_le_mul hle h' (abs_nonneg _) zero_le_one
    rw [← abs_mul, mul_sub, one_mul] at H
    refine (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) H)).trans ?_
    gcongr
    split
    · rename_i heq
      subst q
      have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from (mem_Icc.mp hr).1)
      have ht : (r.totient:ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
      unfold c
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ A * (μ r:ℝ)^2 by positivity)]
    · simp
  simp only [weight, sq]
  rw [twice _ _ g g]
  refine (sum_le_sum fun r hr => sum_le_sum (aux r hr)).trans ?_
  simp only [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, sum_ite_eq, mass, mul_sum, sq]
  rw [sum_congr rfl (fun r hr =>
     if_pos hr : ∀ r ∈ Icc 1 z, (if r ∈ Icc 1 z then A * ((μ r:ℝ) * μ r / r) else 0) =
       A * ((μ r:ℝ) * μ r / r))]
  exact le_of_eq (by ring)

end
end TaylorGalois.Sieve.Weight
