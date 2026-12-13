import TaylorGalois.PrimeSupplyFixed
import TaylorGalois.InertiaDouble

/-!
# Two-cycle tests in the presence of exceptional primes

For finitely many possible small block sizes, use a fixed progression
for each. For larger divisors q of n, a subprogression product bound
costs O(n / √q) in logarithmic weight. This leaves a positive linear
amount of logarithmic weight uniformly for every factorization of n.
-/

namespace TaylorGalois.PrimeSupply
open Reciprocal Finset Filter
open scoped Classical Topology

variable {a : ℤ} {b C n m r q : ℕ} {δ : ℝ} {P Q : ℕ → Prop}

private def Abundant (a : ℤ) (b C n : ℕ) (δ : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ S : Finset ℕ, (∀ p ∈ S, ∃ j, ShortWitness a b C n p j ∧ P j) ∧
    δ * n < Real.log (∏ p ∈ S, (p : ℝ))

private lemma Abundant.mono {ε : ℝ} (h : Abundant a b C n δ P)
    (hle : ε ≤ δ) (hw : ∀ j, P j → Q j) : Abundant a b C n ε Q := by
  obtain ⟨S,hs,hS⟩ := h
  refine ⟨S, ?_, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) hS⟩
  intro p hp
  obtain ⟨j,hj,hp'⟩ := hs p hp
  exact ⟨j,hj,hw _ hp'⟩

private lemma Abundant.choose (h : Abundant a b C n δ P)
    {E : Finset ℕ} (he : ∀ p ∈ E, p.Prime)
    (hl : Real.log (∏ p ∈ E, (p:ℝ)) ≤ δ*n) :
    ∃ j p, ShortWitness a b C n p j ∧ p ∉ E ∧ P j := by
  obtain ⟨S,hs,hS⟩ := h
  have hn : ¬S ⊆ E := by
    intro hsub
    have hp : 0 < ∏ p ∈ S, (p:ℝ) := prod_pos (fun p hm ↦
      by obtain ⟨_,w,_⟩ := hs p hm; exact Nat.cast_pos.mpr w.prime.pos)
    refine hS.not_ge ((Real.log_le_log hp ?_).trans hl)
    exact prod_le_prod_of_subset_of_one_le hsub (fun _ _ ↦ Nat.cast_nonneg _) (fun p hm _ ↦
      by exact_mod_cast (he p hm).one_le)
  obtain ⟨p,hp,hep⟩ := not_subset.mp hn
  obtain ⟨j,w,hj⟩ := hs p hp
  exact ⟨j,p,w,hep,hj⟩

private lemma eventually_trim (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hd : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ {n C P}, a.natAbs ≤ n → q ∣ n → Abundant a b C n δ P →
      Abundant a b C n (δ/2) (fun j ↦ P j ∧ ¬ q ∣ j) := by
  let L := ((2*b+6 : ℕ):ℝ) * Real.log 2
  have hlim : Tendsto (fun q : ℕ ↦ L / Real.sqrt q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually
    (gt_mem_nhds (by positivity : 0 < δ/2))] with q hq hδ
  intro n C P hn hqn hS
  obtain ⟨S,hj,hs⟩ := hS
  choose! j hw hP using hj
  let T := S.filter (fun p ↦ q ∣ j p)
  have hT : (∏ p ∈ T, p) ≤ 2 ^ (weight b q * (n / q)) := by
    refine bad_weight h hb hn hq hqn ?_
    intro p hp
    obtain ⟨hm,hdj⟩ := mem_filter.mp hp
    exact ⟨j p,(hw p hm).toWitness,hdj⟩
  have hpos (U : Finset ℕ) (hU : U ⊆ S) : 0 < ∏ p ∈ U, (p : ℝ) :=
    prod_pos fun p hp ↦ Nat.cast_pos.mpr (hw p (hU hp)).prime.pos
  have hsub : T ⊆ S := filter_subset _ _
  have ht : Real.log (∏ p ∈ T, (p : ℝ)) ≤ δ/2 * n := by
    have hle : (∏ p ∈ T, (p:ℝ)) ≤ 2 ^ (weight b q * (n/q)) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hT
    refine (Real.log_le_log (hpos T hsub) hle).trans ?_
    rw [Real.log_pow]
    refine (mul_le_mul_of_nonneg_right (weight_term (b:=b) hq hqn)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans ?_
    change L / Real.sqrt q < δ / 2 at hδ
    apply le_trans _ (mul_le_mul_of_nonneg_right hδ.le (Nat.cast_nonneg n))
    dsimp [L]
    exact le_of_eq (by ring)
  refine ⟨S \ T, ?_, ?_⟩
  · intro p hp
    obtain ⟨hm,hnt⟩ := mem_sdiff.mp hp
    exact ⟨j p, hw p hm, hP p hm, fun hdj ↦ hnt (mem_filter.mpr ⟨hm,hdj⟩)⟩
  · rw [← prod_sdiff hsub, Real.log_mul (hpos _ sdiff_subset).ne' (hpos T hsub).ne'] at hs
    linarith


private lemma finite_product (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (C M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ m, 2 ≤ m → m < M →
      Abundant a b C n δ (fun j ↦ ¬m ∣ j) := by
  induction M with
  | zero => exact ⟨1,zero_lt_one,Eventually.of_forall (fun _ m _ hm ↦ by omega)⟩
  | succ M ih =>
    obtain ⟨δ,hd,hs⟩ := ih
    by_cases hm : 2 ≤ M
    · obtain ⟨ε,he,hw⟩ := fixed_product h hb hm C
      refine ⟨min δ ε, lt_min hd he, ?_⟩
      filter_upwards [hs,hw] with n hn hwn
      intro m hm' hM
      rcases (Nat.lt_succ_iff.mp hM).eq_or_lt with rfl | hmM
      · exact Abundant.mono hwn (min_le_right _ _) (fun _ h ↦ h)
      · exact (hn m hm' hmM).mono (min_le_left _ _) (fun _ h ↦ h)
    · refine ⟨δ,hd,?_⟩
      filter_upwards [hs] with n hn m hm' hM
      exact hn m hm' (by omega)

private lemma uniform_product (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (C : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ m, 2 ≤ m → m ∣ n →
      Abundant a b C n δ (fun j ↦ ¬m ∣ j) := by
  obtain ⟨δ,hd,hs⟩ := fixed_product h hb (by decide : 2 ≤ 2) C
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_trim h hb hd)
  obtain ⟨ε,he,hw⟩ := finite_product h hb C M
  refine ⟨min (δ/2) ε, lt_min (by positivity) he, ?_⟩
  filter_upwards [hs,hw,eventually_ge_atTop a.natAbs] with n hn hwn hl
  intro m hm hmn
  rcases lt_or_ge m M with hmM | hmM
  · exact (hwn m hm hmM).mono (min_le_right _ _) (fun _ h ↦ h)
  · have hh : Abundant a b C n δ (fun j ↦ ¬2 ∣ j) := hn
    exact (hM m hmM hl hmn hh).mono (min_le_left _ _) (fun _ h ↦ h.2)

/-- A positive exponential loss is allowed in the two numerical tests,
uniformly in the degree. The constant may depend on a and b. -/
theorem eventually_tests (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (C : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ E : Finset ℕ, (∀ p ∈ E, p.Prime) →
      Real.log (∏ p ∈ E, (p:ℝ)) ≤ δ*n →
        Inertia.Tests (fun j ↦ ∃ p, Witness a b n p j ∧ n+C < p ∧ p ∉ E) n := by
  obtain ⟨δ,hd,hs⟩ := uniform_product h hb C
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_trim h hb hd)
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop (M*M),eventually_ge_atTop 2,
    eventually_ge_atTop a.natAbs] with n hn hl hn2 ha
  intro E he hle
  constructor
  · obtain ⟨j,p,w,hp,_⟩ := ((hn n hn2 (dvd_refl _)).mono
      (half_le_self hd.le) (fun _ h ↦ h)).choose he hle
    exact ⟨j,w.short,w.upper,w.not_dvd_degree,p,w.toWitness,w.margin,hp⟩
  · intro m r hm hmr heq
    have hr : M ≤ r := by
      by_contra! h'
      exact hl.not_gt (heq ▸ Nat.mul_lt_mul_of_lt_of_lt (hmr.trans_lt h') h')
    have hm' : m ∣ n := ⟨r,heq.symm⟩
    have hr' : r ∣ n := ⟨m,by rw [mul_comm, heq]⟩
    obtain ⟨j,p,w,hp,hj,hk⟩ := (hM r hr ha hr' (hn m hm hm')).choose he hle
    exact ⟨j,w.lower,w.upper,hj,hk,p,w.toWitness,w.margin,hp⟩

end TaylorGalois.PrimeSupply
