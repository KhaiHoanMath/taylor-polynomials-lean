import TaylorGalois.SliceSize
import TaylorGalois.SliceAvoid
import TaylorGalois.PrimeSupplyFrequency

/-! # Alternating containment under a fixed numerical loss

Within the selected progression all indices are coprime to its modulus.
A fixed divisor excludes at most half the logarithmic mass asymptotically.
For a large divisor use the elementary subprogression bound instead.
-/

namespace TaylorGalois.Slice
open Filter Finset PrimeSupply Reciprocal Central Polynomial
open scoped Classical Topology

variable {a : ℤ} {b c q r n : ℕ} {v : ℕ → ℕ → ℚ} (h : Profile a b c q r)
include h

theorem Profile.large_loss (ha : a.natAbs.Coprime b) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, a.natAbs ≤ n → d ∣ n →
      ∀ S : Finset ℕ, (∀ p ∈ S, ∃ j, Witness a b n p j ∧ d ∣ j) →
        mass S ≤ 1/10 * width b c q * n := by
  let L := ((2*b+6 : ℕ):ℝ) * Real.log 2
  have hlim : Tendsto (fun d : ℕ => L / Real.sqrt d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually
    (gt_mem_nhds (by linarith [h.positive] : 0 < 1/10 * width b c q))] with d hd hδ
  intro n hn hdn S hs
  have hp (p : ℕ) (h' : p ∈ S) : 0 < (p:ℝ) := by
    obtain ⟨_,w,_⟩ := hs p h'
    exact Nat.cast_pos.mpr w.prime.pos
  have hle : (∏ p ∈ S, (p:ℝ)) ≤ 2 ^ (weight b d * (n/d)) := by
    rw [← Nat.cast_prod]
    exact_mod_cast bad_weight ha h.large hn hd hdn hs
  rw [mass,← Real.log_prod (fun p h' => (hp p h').ne')]
  refine (Real.log_le_log (prod_pos hp) hle).trans ?_
  rw [Real.log_pow]
  refine (mul_le_mul_of_nonneg_right (weight_term (b:=b) hd hdn)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans ?_
  change L / Real.sqrt d < 1/10 * width b c q at hδ
  apply le_trans _ (mul_le_mul_of_nonneg_right hδ.le (Nat.cast_nonneg n))
  dsimp [L]
  exact le_of_eq (by ring)


theorem Profile.avoiding (ha : a.natAbs.Coprime b) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ packet b c q r n →
      3/4 * width b c q * n < mass S → ∀ j : ℕ → ℕ,
      (∀ p ∈ S, Witness a b n p (j p) ∧ a+b*(j p:ℤ) = (c:ℤ)*p ∧ (j p).Coprime q) →
      ∀ m l : ℕ, 2 ≤ m → m ≤ l → m*l=n → ∃ p ∈ S, ¬m ∣ j p ∧ ¬l ∣ j p := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.large_loss ha)
  filter_upwards [h.fixed_loss M, eventually_ge_atTop (M*M),eventually_ge_atTop a.natAbs]
    with n hs hn ha'
  intro S hS hm j hj m l hm' hl heq
  have hl' : M ≤ l := by
    by_contra! h'
    exact hn.not_gt (heq ▸ Nat.mul_lt_mul_of_lt_of_lt (hl.trans_lt h') h')
  let T (d : ℕ) := S.filter (fun p => d ∣ j p)
  have hh (d : ℕ) (hd : M ≤ d) (hdn : d ∣ n) :
      mass (T d) ≤ 1/10 * width b c q * n := by
    apply hM d hd n ha' hdn
    intro p hp
    obtain ⟨hp',hd'⟩ := mem_filter.mp hp
    exact ⟨j p,(hj p hp').1,hd'⟩
  have h₂ := hh l hl' ⟨m,by rw [mul_comm,heq]⟩
  have h₁ : mass (T m) ≤ 3/5 * width b c q * n := by
    rcases lt_or_ge m M with h'|h'
    · refine hs m hm' h' _ (Subset.trans (filter_subset _ _) hS) ?_
      intro p hp
      obtain ⟨hp',hd'⟩ := mem_filter.mp hp
      exact ⟨j p,(hj p hp').2.1,(hj p hp').2.2,hd'⟩
    · have := hh m h' ⟨l,heq.symm⟩
      linarith [mul_nonneg h.positive.le (Nat.cast_nonneg n)]
  by_contra! hn'
  have hcover : S ⊆ T m ∪ T l := by
    intro p hp
    by_cases h' : m ∣ j p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hn' p hp h'⟩)
  have := (mass_mono hcover).trans (mass_union _ _)
  linarith [mul_nonneg h.positive.le (Nat.cast_nonneg n)]




variable (F : Type*) [Field F] [NumberField F]

/-- The exact numerical loss of the paper suffices for the eventual
group conclusions. The starting degree in this proof is ineffective. -/
theorem Profile.groups (ha : a.natAbs.Coprime b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0) (hl : Loss a b c q r v) :
    ∀ᶠ n : ℕ in atTop, let f := sectionRow F a b v n
      Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  unfold sectionRow
  filter_upwards [h.avoiding ha,h.total,h.single,h.good hl,eventually_unramifiedAbove F,
    eventually_ge_atTop (400*(a.natAbs+b+0+1))] with n hav ht h₁ hg hF hn
  let P := packet b c q r n
  obtain ⟨E,hE,he,_,hgood⟩ := hg n (mem_Icc.mpr ⟨le_rfl,Nat.le_add_right _ _⟩)
  let S := P \ E
  have hs : S ⊆ P := sdiff_subset
  have hm : 3/4 * width b c q * n < mass S := by
    rw [show S = packet b c q r n \ E from rfl,mass_sub hE]
    linarith
  have hw := mul_nonneg h.positive.le (Nat.cast_nonneg (α:=ℝ) n)
  have hcard : 1 < S.card := by
    by_contra! hle
    have hu := mass_le S (fun p hp => h₁ p (hs hp))
    have := mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ 1 by exact_mod_cast hle)
      (show 0 ≤ 1/10 * width b c q * n by linarith)
    linarith
  have hu := hv n (by omega)
  choose! j w heq hj hlower using (fun p (hp : p ∈ S) =>
    h.index (C:=0) (hs hp) hn (le_refl n) (Nat.le_add_right _ _))
  have good (p : ℕ) (hp : p ∈ S) : GoodWeights n p (j p) (v n) :=
    hgood p (hs hp) _ (heq p hp) (mem_sdiff.mp hp).2
  obtain ⟨p,hp,p',hp',hne⟩ := one_lt_card.mp hcard
  have hjne : j p ≠ j p' := by
    intro he'
    have hcp := heq p hp
    rw [he',heq p' hp'] at hcp
    exact hne (Int.natCast_inj.mp (mul_left_cancel₀
      (by exact_mod_cast h.num.ne' : (c:ℤ) ≠ 0) hcp.symm))
  have hi := weighted_irreducible F (w p hp).toWitness (w p' hp').toWitness hjne
    (by have := hlower p hp; have := hlower p' hp'; omega) hF hu (good p hp) (good p' hp')
  have hd : ((row a b n (v n)).map (Rat.castHom F)).natDegree = n := by
    rw [natDegree_map,(w p hp).toWitness.degree hu]
  have htests : Inertia.Tests (fun i => ∃ z ∈ S, i = j z) n := by
    constructor
    · exact ⟨j p,(w p hp).short,(w p hp).upper,(w p hp).not_dvd_degree,p,hp,rfl⟩
    · intro m l hm' hl' he'
      obtain ⟨z,hz,hz₁,hz₂⟩ := hav S hs hm j (fun z hz =>
        ⟨(w z hz).toWitness,heq z hz,hj z hz⟩) m l hm' hl' he'
      exact ⟨j z,(w z hz).lower,(w z hz).upper,hz₁,hz₂,z,hz,rfl⟩
  refine ⟨hi,Inertia.Types.large_image ?_ hi hd (by omega)⟩
  apply htests.mono
  rintro i ⟨z,hz,rfl⟩
  have wz := (w z hz).toWitness
  have : Fact z.Prime := ⟨wz.prime⟩
  simpa only [wz.degree hu] using
    Inertia.twoEdge_cycles (wz.twoEdge_weights hu (good z hz))
      (by rw [wz.degree hu]; exact wz.large) (hF z wz.prime wz.large) rfl

end TaylorGalois.Slice
