import TaylorGalois.ProgressionLimit

/-!
# Prime supply in fixed residue classes

We use a product version on proportional intervals so we can afford
exceptional primes.
-/

namespace TaylorGalois.PrimeSupply
open Filter Finset
open scoped Topology

variable {q : ℕ} [NeZero q] (a : ZMod q)

private def primes (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter fun p ↦ (p : ZMod q) = a

omit [NeZero q] in
private lemma mem_primes {p N : ℕ} :
    p ∈ primes a N ↔ (p ≤ N ∧ p.Prime) ∧ (p : ZMod q) = a := by
  simp only [primes, mem_filter, Nat.mem_primesLE]


private lemma scaled_limit (ha : IsUnit a) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ (∑ p ∈ primes a ⌊t * n⌋₊, Real.log p) / (n : ℝ))
      atTop (𝓝 ((q.totient : ℝ)⁻¹ * t)) := by
  have htop : Tendsto (fun n : ℕ ↦ ⌊t * n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
  have hlim : Tendsto (fun N : ℕ ↦ (∑ p ∈ primes a N, Real.log p) / N)
      atTop (𝓝 (q.totient : ℝ)⁻¹) := progression_limit a ha
  refine ((hlim.comp htop).mul
    ((tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply, ← mul_div_assoc, div_mul_cancel₀ _
    (Nat.cast_ne_zero.mpr (ne_of_gt hn) : (⌊t * n⌋₊ : ℝ) ≠ 0)]


/-- A proportional interval in a fixed reduced residue class contains primes
whose product grows exponentially with the scale. -/
theorem eventually_primes_product (ha : IsUnit a) {t u : ℝ} (ht : 0 < t) (htu : t < u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ t * n < p ∧ (p : ℝ) ≤ u * n ∧ (p : ZMod q) = a) ∧
      δ * n < Real.log (∏ p ∈ S, (p : ℝ)) := by
  have hu := ht.trans htu
  have hlim := (scaled_limit a ha (ht.trans htu)).sub
    (scaled_limit a ha ht)
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
  obtain ⟨δ, hδ, hd⟩ := exists_between (sub_pos.mpr
    (mul_lt_mul_of_pos_left htu (inv_pos.mpr hφ)))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds hd), eventually_gt_atTop 0] with n hn hn0
  let S := primes a ⌊u * n⌋₊ \ primes a ⌊t * n⌋₊
  have hs (p) (hp : p ∈ S) : p.Prime ∧ t * n < p ∧ (p : ℝ) ≤ u * n ∧ (p : ZMod q) = a := by
    obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
    obtain ⟨⟨hpu, hpr⟩, hpa⟩ := (mem_primes a).mp hp₁
    refine ⟨hpr, lt_of_not_ge fun h ↦ hp₂ ?_, (Nat.le_floor_iff (by positivity)).mp hpu, hpa⟩
    exact (mem_primes a).mpr ⟨⟨Nat.le_floor h, hpr⟩, hpa⟩
  refine ⟨S, hs, ?_⟩
  have hsub : primes a ⌊t * n⌋₊ ⊆ primes a ⌊u * n⌋₊ := by
    intro p hp
    obtain ⟨⟨hp₁, hp₂⟩, hp₃⟩ := (mem_primes a).mp hp
    exact (mem_primes a).mpr ⟨⟨hp₁.trans (Nat.floor_mono
      (mul_le_mul_of_nonneg_right htu.le (Nat.cast_nonneg n))), hp₂⟩, hp₃⟩
  rw [Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr (hs p hp).1.ne_zero)]
  dsimp [S]
  rw [sum_sdiff_eq_sub hsub]
  change δ < _ / (n : ℝ) - _ / (n : ℝ) at hn
  rw [← sub_div, lt_div_iff₀ (by positivity : 0 < (n : ℝ))] at hn
  exact hn

/-- The primes in a fixed progression and a proportional interval. -/
noncomputable def band (t u : ℝ) (n : ℕ) : Finset ℕ :=
  primes a ⌊u*n⌋₊ \ primes a ⌊t*n⌋₊

omit [NeZero q] in
theorem mem_band {t u : ℝ} (ht : 0 < t) (htu : t < u) {p n : ℕ} :
    p ∈ band a t u n ↔ p.Prime ∧ t*n < p ∧ (p:ℝ) ≤ u*n ∧ (p : ZMod q) = a := by
  have hu := ht.trans htu
  rw [band,Finset.mem_sdiff,mem_primes,mem_primes,Nat.le_floor_iff (by positivity),
    Nat.le_floor_iff (by positivity)]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
    exact ⟨h₂,lt_of_not_ge (fun h => h₄ ⟨⟨h,h₂⟩,h₃⟩),h₁,h₃⟩
  · rintro ⟨hp,h₁,h₂,h₃⟩
    exact ⟨⟨⟨h₂,hp⟩,h₃⟩,fun h => h₁.not_ge h.1.1⟩

theorem band_limit (ha : IsUnit a) {t u : ℝ} (ht : 0 < t) (htu : t < u) :
    Tendsto (fun n : ℕ => (∑ p ∈ band a t u n, Real.log p) / (n : ℝ))
      atTop (𝓝 ((u-t)/(q.totient:ℝ))) := by
  rw [div_eq_inv_mul,mul_sub]
  refine ((scaled_limit a ha (ht.trans htu)).sub (scaled_limit a ha ht)).congr fun n => ?_
  have hsub : primes a ⌊t*n⌋₊ ⊆ primes a ⌊u*n⌋₊ := by
    intro p hp
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (mem_primes a).mp hp
    exact (mem_primes a).mpr ⟨⟨h₁.trans (Nat.floor_mono
      (mul_le_mul_of_nonneg_right htu.le (Nat.cast_nonneg n))),h₂⟩,h₃⟩
  dsimp only [band]
  rw [sum_sdiff_eq_sub hsub,sub_div]

end TaylorGalois.PrimeSupply
