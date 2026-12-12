import TaylorGalois.InertiaPrimeNorm
import Mathlib.NumberTheory.PrimeCounting

/-!
# Linear combinations of prime averages

Two notions of mean are used. In the Dirichlet case the denominator is
`log (1/(s-1))`. For natural density we divide the partial sum by the
number of primes up to the cutoff. Both means are linear and unchanged
under alteration at finitely many primes.
-/

namespace TaylorGalois.Marks
open Finset Filter Topology

noncomputable section

def primeTerm (f : ℕ → ℝ) (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then f p * (p:ℝ)^(-s) else 0

def DirichletMean (f : ℕ → ℝ) (x : ℝ) : Prop :=
  (∀ s : ℝ, 1 < s → Summable (primeTerm f s)) ∧
    Tendsto (fun s : ℝ => (∑' p, primeTerm f s p) / Real.log (1/(s-1))) (𝓝[>] 1) (𝓝 x)

def NaturalMean (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE N, f p) / (Nat.primeCounting N:ℝ)) atTop (𝓝 x)

variable {ι : Type*} [Fintype ι] {f g : ℕ → ℝ} {x : ℝ}

private theorem finite_term_limit (f : ℕ → ℝ) (N : ℕ) :
    Tendsto (fun s : ℝ => (∑ p ∈ range N, primeTerm f s p) / Real.log (1/(s-1)))
      (𝓝[>] 1) (𝓝 0) := by
  refine Tendsto.div_atTop (a := ∑ p ∈ range N, primeTerm f 1 p)
    ?_ PrimeZeta.log_scale_tendsto
  refine tendsto_finsetSum _ (fun p _ => ?_)
  by_cases hp : p.Prime
  · simp only [primeTerm, if_pos hp]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact tendsto_const_nhds.mul
      (tendsto_const_nhds.rpow tendsto_id.neg (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero)))
  · simp only [primeTerm, if_neg hp]
    exact tendsto_const_nhds

theorem DirichletMean.congr (hf : DirichletMean f x)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → f p = g p) : DirichletMean g x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let r := fun p => g p - f p
  have hs (s : ℝ) (hs : 1 < s) :
      HasSum (primeTerm g s) ((∑' p, primeTerm f s p) + ∑ p ∈ range N, primeTerm r s p) := by
    have hr : HasSum (primeTerm r s) (∑ p ∈ range N, primeTerm r s p) := by
      apply hasSum_sum_of_ne_finset_zero
      intro p hp
      by_cases h : p.Prime
      · simp [primeTerm,r,h,hN p (not_lt.mp (mt mem_range.mpr hp)) h]
      · simp [primeTerm,h]
    apply ((hf.1 s hs).hasSum.add hr).congr_fun
    intro p
    by_cases h : p.Prime
    · simp only [primeTerm, if_pos h,r]
      ring
    · simp [primeTerm,h]
  refine ⟨fun s h => (hs s h).summable,?_⟩
  have ht := hf.2.add (finite_term_limit r N)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  rw [(hs s h).tsum_eq,add_div]

theorem DirichletMean.linear {F : ι → ℕ → ℝ} (hF : ∀ i, DirichletMean (F i) 1)
    (w : ι → ℝ) : DirichletMean (fun p => ∑ i, w i * F i p) (∑ i, w i) := by
  have hs (s : ℝ) (hs : 1 < s) :
      HasSum (primeTerm (fun p => ∑ i, w i * F i p) s) (∑ i, w i * ∑' p, primeTerm (F i) s p) := by
    apply (hasSum_sum (s := univ) (f := fun i p => w i * primeTerm (F i) s p)
      (fun i _ => ((hF i).1 s hs).hasSum.mul_left (w i))).congr_fun
    intro p
    by_cases h : p.Prime
    · simp [primeTerm,h,sum_mul,mul_assoc]
    · simp [primeTerm,h]
  refine ⟨fun s h => (hs s h).summable,?_⟩
  have ht : Tendsto (fun s : ℝ => ∑ i, w i * ((∑' p, primeTerm (F i) s p) /
      Real.log (1/(s-1)))) (𝓝[>] 1) (𝓝 (∑ i, w i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [mul_one] using (hF i).2.const_mul (w i)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  rw [(hs s h).tsum_eq,div_eq_mul_inv _ (Real.log (1/(s-1))),sum_mul]
  simp only [div_eq_mul_inv,mul_assoc]

theorem NaturalMean.congr (hf : NaturalMean f x)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → f p = g p) : NaturalMean g x := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  let r := fun p => g p - f p
  have hr : Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE B, r p) /
      (Nat.primeCounting N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  have ht := (show Tendsto _ _ _ from hf).add hr
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop B] with N hN
  have hsum : (∑ p ∈ Nat.primesLE B, r p) = ∑ p ∈ Nat.primesLE N, r p := by
    refine sum_subset (Nat.primesLE_mono hN) ?_
    intro p hp hp'
    have hp₁ := (Nat.mem_primesLE.mp hp).2
    have hlt : B < p := lt_of_not_ge fun h => hp' (Nat.mem_primesLE.mpr ⟨h,hp₁⟩)
    exact sub_eq_zero.mpr (hB p hlt.le hp₁).symm
  rw [hsum,← add_div,← sum_add_distrib]
  simp [r]

theorem NaturalMean.linear {F : ι → ℕ → ℝ} (hF : ∀ i, NaturalMean (F i) 1)
    (w : ι → ℝ) : NaturalMean (fun p => ∑ i, w i * F i p) (∑ i, w i) := by
  have ht : Tendsto (fun N : ℕ => ∑ i, w i * ((∑ p ∈ Nat.primesLE N, F i p) /
      (Nat.primeCounting N:ℝ))) atTop (𝓝 (∑ i, w i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    unfold NaturalMean at hF
    simpa only [mul_one] using (hF i).const_mul (w i)
  apply ht.congr
  intro N
  rw [sum_comm (s := Nat.primesLE N), div_eq_mul_inv, sum_mul]
  simp only [← mul_sum,div_eq_mul_inv,mul_assoc]

end
end TaylorGalois.Marks
