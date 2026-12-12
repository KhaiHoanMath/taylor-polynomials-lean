import TaylorGalois.NormalPlaces
import Mathlib.Analysis.PSeries

/-!
# Separating degree-one prime ideals in the prime ideal series

The number of primes above a rational prime is at most the absolute
degree. Grouping the series by the rational prime gives summability
for s > 1. The contribution from the higher residue degrees is bounded
uniformly by the convergent series at exponent two.
-/

open NumberField IsDedekindDomain Filter Topology

namespace TaylorGalois.PrimeZeta
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The positive rational prime below a prime ideal. -/
def below (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal).choose

theorem below_spec (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : ℕ, 0 < f ∧ (below v : 𝓞 K) ∈ v.asIdeal ∧ (below v).Prime ∧
      v.asIdeal.absNorm = below v ^ f :=
  (Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal).choose_spec

theorem below_prime (v : HeightOneSpectrum (𝓞 K)) : (below v).Prime := by
  obtain ⟨_,_,_,h,_⟩ := below_spec v
  exact h

private theorem primes_card (P : Ideal ℤ) [P.IsMaximal] (K : Type*) [Field K] [NumberField K] :
    Nat.card (P.primesOver (𝓞 K)) ≤ Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank P,
    Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro Q _
  have : Q.1.IsPrime := Q.2.1
  exact Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

theorem below_card (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    Finite {v : HeightOneSpectrum (𝓞 K) // below v = p} ∧
      Nat.card {v : HeightOneSpectrum (𝓞 K) // below v = p} ≤ Module.finrank ℚ K := by
  by_cases hp : p.Prime
  · let P := Ideal.span {(p:ℤ)}
    have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hP : P.IsPrime := (Ideal.span_singleton_prime hpn).mpr (Nat.prime_iff_prime_int.mp hp)
    have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
      (Submodule.span_singleton_eq_bot.mp.mt hpn) hP
    let f : {v : HeightOneSpectrum (𝓞 K) // below v = p} → P.primesOver (𝓞 K) :=
      fun v => ⟨v.1.asIdeal,v.1.isPrime,⟨(Places.over_span hp _ (by
        obtain ⟨_,_,hm,_⟩ := below_spec v.1
        rw [v.property] at hm
        exact hm)).symm⟩⟩
    have hf : Function.Injective f := by
      intro v w he
      exact Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val he))
    exact ⟨Finite.of_injective f hf,(Nat.card_le_card_of_injective f hf).trans (primes_card P K)⟩
  · have : IsEmpty {v : HeightOneSpectrum (𝓞 K) // below v = p} :=
      ⟨fun v => hp (v.2 ▸ below_prime v.1)⟩
    exact ⟨inferInstance, by simp⟩

/-- Series pulled back from rational primes are controlled by the field degree. -/
theorem summable_below (K : Type*) [Field K] [NumberField K]
    {g : ℕ → ℝ} (hg : Summable g) (hg0 : ∀ p, 0 ≤ g p) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) => g (below v)) ∧
    (∑' v : HeightOneSpectrum (𝓞 K), g (below v)) ≤
      (Module.finrank ℚ K : ℝ) * ∑' p : ℕ, g p := by
  let S := fun p : ℕ => {v : HeightOneSpectrum (𝓞 K) | below v = p}
  let f := fun v : HeightOneSpectrum (𝓞 K) => g (below v)
  have h0 : 0 ≤ f := fun _ => hg0 _
  have hf (p : ℕ) : (∑' v : S p, f v) ≤ (Module.finrank ℚ K : ℝ) * g p := by
    have he : (fun v : S p => f v) = fun _ : S p => g p :=
      funext fun v => congrArg g v.2
    rw [he,tsum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (below_card K p).2) (hg0 _)
  have hs : Summable fun p => ∑' v : S p, f v :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => hg0 _)) hf (hg.mul_left _)
  have ht : Summable f := by
    apply (summable_partition h0 (s:=S)
      (fun v => ⟨below v,rfl,fun _ hy => Eq.symm hy⟩)).mpr
    refine ⟨fun p => ?_,hs⟩
    have : Finite (S p) := (below_card K p).1
    exact Summable.of_finite
  refine ⟨ht,?_⟩
  have h := hs.tsum_le_tsum hf (hg.mul_left _)
  rw [tsum_mul_left] at h
  exact (ht.hasSum.tsum_fiberwise below).tsum_eq.ge.trans h

theorem summable_prime_ideals (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) => (v.asIdeal.absNorm : ℝ)^(-s)) := by
  have hg := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  apply Summable.of_nonneg_of_le (fun v => by positivity) _ (summable_below K hg
    (fun p => by positivity)).1
  intro v
  obtain ⟨f,hf,_,hp,he⟩ := below_spec v
  apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp.pos) _ (by linarith)
  exact_mod_cast (show below v ≤ v.asIdeal.absNorm by
    rw [he]; exact Nat.le_self_pow (by omega) _)

private def first (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if v.asIdeal.absNorm.Prime then (v.asIdeal.absNorm:ℝ)^(-s) else 0

private theorem first_le (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) :
    first s v ≤ (v.asIdeal.absNorm:ℝ)^(-s) := by
  unfold first
  split
  · exact le_rfl
  positivity

private theorem summable_first (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (first (K:=K) s) :=
  Summable.of_nonneg_of_le (fun _ => by unfold first; split <;> positivity)
    (first_le s) (summable_prime_ideals K hs)

/-- Grouping the contribution of prime absolute norms by their value. -/
private theorem hasSum_norms (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    HasSum (fun p : ℕ => if p.Prime then
      (Nat.card {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.absNorm = p} : ℝ) * (p:ℝ)^(-s) else 0)
      (∑' v : HeightOneSpectrum (𝓞 K), first s v) := by
  apply ((summable_first K hs).hasSum.tsum_fiberwise (fun v => v.asIdeal.absNorm)).congr_fun
  intro p
  let S := {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.absNorm = p}
  change (if p.Prime then (Nat.card S : ℝ) * (p:ℝ)^(-s) else 0) =
    ∑' v : S, first s v.1
  have he : (fun v : S => first s v.1) = (fun _ : S => if p.Prime then (p:ℝ)^(-s) else 0) := by
    funext v
    unfold first
    rw [v.property]
  rw [he,tsum_const,nsmul_eq_mul]
  split <;> simp

theorem summable_prime_norms (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (fun p : ℕ => if p.Prime then
      (Nat.card {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.absNorm = p} : ℝ) * (p:ℝ)^(-s) else 0) :=
  (hasSum_norms K hs).summable

private theorem higher_le {s : ℝ} (hs : 1 < s) (v : HeightOneSpectrum (𝓞 K)) :
    (v.asIdeal.absNorm:ℝ)^(-s) - first s v ≤ ((below v : ℝ)^2)⁻¹ := by
  unfold first
  split
  · rw [sub_self]; positivity
  rename_i h
  obtain ⟨f,hf,_,hp,he⟩ := below_spec v
  have hf' : 2 ≤ f := by
    by_contra! h'
    rw [he, show f = 1 by omega,pow_one] at h
    exact h hp
  have hle : below v ^ 2 ≤ v.asIdeal.absNorm := he ▸ Nat.pow_le_pow_right hp.pos hf'
  have hpos : 1 ≤ (below v : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hp.one_le)
  rw [sub_zero,← Real.rpow_neg_one]
  exact (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (below v : ℝ)^2)
    (by exact_mod_cast hle) (by linarith : -s ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le hpos (by linarith))

/-- Uniform bound for the discarded higher residue degrees. -/
theorem prime_norm_difference (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    let Δ := (∑' v : HeightOneSpectrum (𝓞 K), (v.asIdeal.absNorm:ℝ)^(-s)) -
      ∑' p : ℕ, if p.Prime then
        (Nat.card {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.absNorm = p} : ℝ) * (p:ℝ)^(-s)
      else 0
    0 ≤ Δ ∧ Δ ≤ (Module.finrank ℚ K : ℝ) * ∑' p : ℕ, ((p:ℝ)^2)⁻¹ := by
  dsimp only
  have hf := summable_prime_ideals K hs
  have hg := summable_first K hs
  rw [(hasSum_norms K hs).tsum_eq, ← hf.tsum_sub hg]
  have hh := summable_below K (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
    (fun p => by positivity)
  exact ⟨tsum_nonneg fun v => sub_nonneg.mpr (first_le s v),
    ((hf.sub hg).tsum_le_tsum (higher_le hs) hh.1).trans hh.2⟩

theorem log_scale_tendsto :
    Tendsto (fun s : ℝ => Real.log (1/(s-1))) (𝓝[>] 1) atTop := by
  have ht : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
      simpa using h.sub_const 1
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr (show 1 < s from hs)
  simpa only [Function.comp_def,one_div] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)

/-- Passing to the series of degree-one primes preserves the logarithmic limit. -/
theorem prime_norm_limit_of_prime_ideal_limit (K : Type*) [Field K] [NumberField K]
    (hi : Tendsto (fun s : ℝ => (∑' v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal.absNorm:ℝ)^(-s)) / Real.log (1/(s-1))) (𝓝[>] 1) (𝓝 1)) :
    Tendsto (fun s : ℝ => (∑' p : ℕ, if p.Prime then
      (Nat.card {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.absNorm = p} : ℝ) * (p:ℝ)^(-s)
      else 0) / Real.log (1/(s-1))) (𝓝[>] 1) (𝓝 1) := by
  let c := (Module.finrank ℚ K : ℝ) * ∑' p : ℕ, ((p:ℝ)^2)⁻¹
  have hc := hi.sub (log_scale_tendsto.const_div_atTop c)
  rw [sub_zero] at hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hi
  · filter_upwards [self_mem_nhdsWithin,log_scale_tendsto.eventually (eventually_ge_atTop 0)]
      with s hs hlog
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (sub_le_comm.mp (prime_norm_difference K hs).2) hlog
  filter_upwards [self_mem_nhdsWithin,log_scale_tendsto.eventually (eventually_ge_atTop 0)]
    with s hs hlog
  exact div_le_div_of_nonneg_right (sub_nonneg.mp (prime_norm_difference K hs).1) hlog

end
end TaylorGalois.PrimeZeta
