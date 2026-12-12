import TaylorGalois.CatalanReduction
import TaylorGalois.ArithFrob
import TaylorGalois.FrobAction
import TaylorGalois.CentralSign
import TaylorGalois.Permutation
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Algebra.ZMod

/-!
# Frobenius on the roots of Catalan sections

We work with the monic reciprocal `Q`. Reduction at a prime of its splitting
field gives labels for the roots and an actual element of the Galois image.
At a prime of separable reduction the labels are pairwise distinct.
-/

open NumberField Polynomial Finset Equiv Equiv.Perm MulAction

namespace TaylorGalois.Catalan

open Central

noncomputable section

private theorem map_resultant_Q {R : Type} [Field R] (φ : ℤ →+* R) (n : ℕ) :
    φ (resultant (Q ℤ n) (derivative (Q ℤ n)) n n) =
      resultant (Q R n) (derivative (Q R n)) := by
  rw [← resultant_map_map, ← derivative_map, map_Q]
  have hd := (Q_monic (R := R) n).2
  have hl : (derivative (Q R n)).natDegree ≤ n := by
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hd.le)
  conv_lhs => arg 4; rw [← Nat.add_sub_of_le hl]
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, show (Q R n).coeff n = (c 0 : R) from coeff_Q (j := 0) (by omega),
    c_zero, Nat.cast_one, one_pow, one_mul, hd]

/-- A prime of separable reduction proves separability in characteristic zero. -/
theorem Q_separable_of_mod {n p : ℕ} [Fact p.Prime]
    (hp : (Q (ZMod p) n).Separable) : (Q ℚ n).Separable := by
  have hZ : resultant (Q ℤ n) (derivative (Q ℤ n)) n n ≠ 0 := by
    intro he
    have h := (isUnit_resultant_iff_isCoprime (Q_monic n).1).mpr hp
    rw [← map_resultant_Q (Int.castRingHom (ZMod p)) n, he, map_zero] at h
    exact h.ne_zero rfl
  rw [separable_def, ← isUnit_resultant_iff_isCoprime (Q_monic n).1,
    ← map_resultant_Q (Int.castRingHom ℚ) n, isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr hZ

variable {K : Type} [Field K] [NumberField K] {n p : ℕ}

private def integralRoot (i : (Q ℚ n).rootSet K) : 𝓞 K := by
  refine ⟨i.val, Q ℤ n, (Q_monic n).1, ?_⟩
  have h := (mem_rootSet.mp i.property).2
  rw [← eval_map_algebraMap, map_Q] at h
  rwa [eval₂_eq_eval_map, map_Q]

private theorem integral_factor (hs : (Q ℚ n).Separable)
    (hK : ((Q ℚ n).map (algebraMap ℚ K)).Splits) :
    Q (𝓞 K) n = ∏ i : (Q ℚ n).rootSet K, (X - C (integralRoot i)) := by
  classical
  apply Polynomial.map_injective (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  rw [map_Q, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  let s : (Q ℚ n).rootSet K → K := Subtype.val
  change Q K n = ∏ i, (X - C (s i))
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C s univ) (Q_monic n).1
  · refine Finset.prod_dvd_of_coprime
      (fun _ _ _ _ h => pairwise_coprime_X_sub_C (show Function.Injective s from
        Subtype.val_injective) h) ?_
    intro i _
    apply dvd_iff_isRoot.mpr
    have h := (mem_rootSet.mp i.property).2
    rwa [← eval_map_algebraMap, map_Q] at h
  · rw [(Q_monic n).2, natDegree_finsetProd_X_sub_C_eq_card, card_univ,
      card_rootSet_eq_natDegree hs hK, (Q_monic n).2]

/-- Arithmetic Frobenius with integral root labels, including at ramified primes. -/
theorem Q_frobenius_model (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p n : ℕ} [Fact p.Prime] (hs : (Q ℚ n).Separable)
    [hK : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits)] :
    ∃ τ ∈ (Gal.galActionHom (Q ℚ n) K).range,
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : Algebra (ZMod p) k)
      (r : (Q ℚ n).rootSet K → k),
      (Q (ZMod p) n).map (algebraMap (ZMod p) k) =
        ∏ i : (Q ℚ n).rootSet K, (X - C (r i)) ∧
      ∀ i, r (τ i) = r i ^ p := by
  classical
  obtain ⟨k, hk, hfin, hc, ρ, σ, hσ⟩ := exists_arithFrob K (Fact.out : p.Prime)
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let r : (Q ℚ n).rootSet K → k := fun i => ρ (integralRoot i)
  let u := Gal.restrict (Q ℚ n) K σ
  let τ := Gal.galActionHom (Q ℚ n) K u
  have hf : ∀ i, r (τ i) = r i ^ p := by
    intro i
    change ρ (integralRoot (τ i)) = ρ (integralRoot i) ^ p
    rw [← hσ]
    congr 1
    apply Subtype.ext
    exact Gal.galActionHom_restrict (Q ℚ n) K σ i
  refine ⟨τ, ⟨u,rfl⟩, k, hk, hfin, inferInstance, r, ?_, hf⟩
  rw [map_Q, ← map_Q ρ, integral_factor hs hK.out, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, r]

section Permutations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A cycle through one letter has length `m` if its length divides `m`
but divides none of the maximal proper divisors of `m`. -/
private theorem cycle_length {m : ℕ} (hm : 1 < m)
    {σ : Perm α} (he : σ ^ m = 1) {i : α}
    (hproper : ∀ l : ℕ, l.Prime → l ∣ m → (σ ^ (m / l)) i ≠ i) :
    σ i ≠ i ∧ (σ.cycleOf i).support.card = m := by
  have hi : σ i ≠ i := by
    intro h
    obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hm.ne'
    exact hproper l hl hld (pow_apply_eq_self_of_apply_eq_self h _)
  have hc := isCycle_cycleOf σ hi
  have hdiv : ∀ d : ℕ, (σ ^ d) i = i ↔ (σ.cycleOf i).support.card ∣ d := by
    intro d
    rw [← cycleOf_pow_apply_self, ← zpow_natCast,
      cycle_zpow_mem_support_iff hc (by simpa [cycleOf_apply_self] using hi),
      ← Int.dvd_iff_emod_eq_zero, Int.natCast_dvd_natCast]
  refine ⟨hi, ?_⟩
  obtain ⟨k,hk⟩ := (hdiv m).mp (by rw [he]; rfl)
  by_cases hk1 : k = 1
  · simpa [hk1] using hk.symm
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hk1
  have hd : l ∣ m := hk.symm ▸ dvd_mul_of_dvd_right hld _
  apply False.elim (hproper l hl hd _)
  rw [hdiv, Nat.dvd_div_iff_mul_dvd hd, hk, mul_comm l]
  exact mul_dvd_mul_left _ hld

private theorem complement_unique (s : Finset α) (hs : s.card + 1 = Nat.card α)
    {x y : α} (hx : x ∉ s) (hy : y ∉ s) : x = y := by
  have h : sᶜ.card = 1 := by
    rw [card_compl, ← Nat.card_eq_fintype_card, ← hs]; omega
  obtain ⟨a,ha⟩ := card_eq_one.mp h
  have hx' := mem_compl.mpr hx
  have hy' := mem_compl.mpr hy
  rw [ha, mem_singleton] at hx' hy'
  exact hx'.trans hy'.symm

private theorem one_fixed_cycle {σ : Perm α} {i : α} (hi : σ i ≠ i)
    (hs : (σ.cycleOf i).support.card + 1 = Nat.card α) :
    σ.IsCycle ∧ σ.support.card + 1 = Nat.card α := by
  have he : σ.cycleOf i = σ := by
    ext x
    by_cases hx : σ.SameCycle i x
    · rw [cycleOf_apply, if_pos hx]
    · rw [cycleOf_apply, if_neg hx]
      apply complement_unique (σ.cycleOf i).support hs
      · rwa [mem_support_cycleOf_iff' hi]
      · rwa [mem_support_cycleOf_iff' hi, sameCycle_apply_right]
  exact ⟨he ▸ isCycle_cycleOf σ hi, by rwa [he] at hs⟩

private theorem transitive_with_derangement {G : Subgroup (Perm α)} {σ δ : Perm α}
    (hσ : σ ∈ G) (hc : σ.IsCycle) (hs : σ.support.card + 1 = Nat.card α)
    (hδ : δ ∈ G) (hd : ∀ x, δ x ≠ x) : IsPretransitive G α := by
  have move : ∀ x, ∃ g ∈ G, g x ∈ σ.support := by
    intro x
    by_cases hx : x ∈ σ.support
    · exact ⟨1, G.one_mem, hx⟩
    · exact ⟨δ, hδ, by_contra fun hy => hd x (complement_unique _ hs hy hx)⟩
  apply (isPretransitive_iff G α).mpr
  intro x y
  obtain ⟨a,ha,hx⟩ := move x
  obtain ⟨b,hb,hy⟩ := move y
  obtain ⟨j,hj⟩ := hc.sameCycle (mem_support.mp hx) (mem_support.mp hy)
  refine ⟨⟨b⁻¹ * σ^j * a, G.mul_mem (G.mul_mem (G.inv_mem hb) (G.zpow_mem hσ j)) ha⟩, ?_⟩
  change (b⁻¹ * σ ^ j * a) x = y
  rw [mul_apply, mul_apply, hj]
  exact b.symm_apply_apply y

end Permutations

/-- Modular data singling out a cycle of length `n-1`. Each shorter power
tested here can fix only the root `a`. -/
def LongWitness (p n : ℕ) : Prop :=
  Q (ZMod p) n ∣ X^(p^(n-1)) - X ∧
  ∃ a : ZMod p, ∀ l : ℕ, l.Prime → l ∣ n - 1 →
    ∃ u v : (ZMod p)[X], u * Q (ZMod p) n + v * (X^(p^((n-1)/l)) - X) = X - C a

/-- There is a power fixing at least `n-2` letters, but not every letter. -/
def SwapWitness (q n : ℕ) : Prop :=
  (Q (ZMod q) n).Separable ∧
  ∃ (d : ℕ) (h : (ZMod q)[X]), h ∣ Q (ZMod q) n ∧ n ≤ h.natDegree + 2 ∧
    h ∣ X^(q^d) - X ∧ ¬ Q (ZMod q) n ∣ X^(q^d) - X

private theorem label_root {s : ℕ} [Fact s.Prime]
    {k : Type} [Field k] [Algebra (ZMod s) k] {α : Type} [Fintype α]
    {r : α → k} (hh : (Q (ZMod s) n).map (algebraMap (ZMod s) k) =
      ∏ i : α, (X - C (r i))) (i : α) :
    ((Q (ZMod s) n).map (algebraMap (ZMod s) k)).IsRoot (r i) := by
  rw [hh, ← dvd_iff_isRoot]
  exact Finset.dvd_prod_of_mem _ (mem_univ i)

open scoped Classical

private theorem group_long_cycle [IsGalois ℚ K] [Fact p.Prime] (hn : 3 ≤ n)
    (hs : (Q ℚ n).Separable) [hK : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits)]
    (hcard : Nat.card ((Q ℚ n).rootSet K) = n)
    (hp : LongWitness p n) :
    ∃ σ ∈ (Gal.galActionHom (Q ℚ n) K).range,
      σ.IsCycle ∧ σ.support.card + 1 = Nat.card ((Q ℚ n).rootSet K) := by
  classical
  obtain ⟨hd, a, hproper⟩ := hp
  have hsep := (galois_poly_separable (K := ZMod p) p _ (dvd_pow_self p
    (by omega : n - 1 ≠ 0))).of_dvd hd
  obtain ⟨σ,hσ,k,hk,hfin,ha,r,hh,hf⟩ := Q_frobenius_model K (p := p) hs
  have hn' : Nontrivial ((Q ℚ n).rootSet K) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hcard]
    omega
  let φ := algebraMap (ZMod p) k
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ φ a := by
    by_contra! hx
    obtain ⟨x,y,hxy⟩ := exists_pair_ne ((Q ℚ n).rootSet K)
    exact hxy (frob_labels_injective hsep hh ((hx x).trans (hx y).symm))
  have he := (frob_pow_eq_one_iff_dvd hsep hh hf (n-1)).mpr hd
  have hsmall : ∀ l : ℕ, l.Prime → l ∣ n-1 → (σ ^ ((n-1)/l)) i ≠ i := by
    intro l hl hld he'
    obtain ⟨u,v,hu⟩ := hproper l hl hld
    have hz := (frob_fixed_iff hsep hh hf _ i).mp he'
    have hr := label_root hh i
    have h := congrArg (fun g : (ZMod p)[X] => (g.map φ).eval (r i)) hu
    change (Polynomial.eval (r i) ((Q (ZMod p) n).map φ)) = 0 at hr
    unfold IsRoot at hz
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      map_X, map_C, eval_add, eval_mul, hz, hr, mul_zero, add_zero] at h
    exact hi (sub_eq_zero.mp (by simpa using h.symm))
  obtain ⟨him,hdm⟩ := cycle_length (by omega : 1 < n-1) he hsmall
  exact ⟨σ,hσ,one_fixed_cycle him (by rw [hdm,hcard]; omega)⟩

private theorem group_derangement [IsGalois ℚ K] {s : ℕ} [Fact s.Prime]
    (hs : (Q ℚ n).Separable) [hK : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits)]
    (h : IsCoprime (Q (ZMod s) n) (X^s - X)) :
    ∃ δ ∈ (Gal.galActionHom (Q ℚ n) K).range, ∀ i, δ i ≠ i := by
  obtain ⟨δ,hδ,k,hk,hfin,ha,r,hh,hf⟩ := Q_frobenius_model K (p := s) hs
  obtain ⟨u,v,hu⟩ := h
  refine ⟨δ,hδ,?_⟩
  intro i hi
  have he : r i ^ s = r i := (hf i).symm.trans (congrArg r hi)
  have hr := label_root hh i
  unfold IsRoot at hr
  have h' := congrArg (fun g : (ZMod s)[X] =>
    (g.map (algebraMap (ZMod s) k)).eval (r i)) hu
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    map_X, Polynomial.map_one, eval_add, eval_mul, hr, mul_zero, eval_sub, eval_pow, eval_X,
    he, sub_self, add_zero, eval_one] at h'
  exact zero_ne_one h'

private theorem group_swap [IsGalois ℚ K] {q : ℕ} [Fact q.Prime]
    (hs : (Q ℚ n).Separable) [hK : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits)]
    (hcard : Nat.card ((Q ℚ n).rootSet K) = n)
    (hq : SwapWitness q n) :
    ∃ τ ∈ (Gal.galActionHom (Q ℚ n) K).range, τ.IsSwap := by
  classical
  obtain ⟨hsep,d,h,hh₁,hh₂,hh₃,hh₄⟩ := hq
  obtain ⟨τ,hτ,k,hk,hfin,ha,r,hh,hf⟩ := Q_frobenius_model K (p := q) hs
  have hne := mt (frob_pow_eq_one_iff_dvd hsep hh hf d).mp hh₄
  have hfix := natDegree_le_fixed_frob hsep hh hf hh₁ hh₃
  let F := {i | (τ ^ d) i = i}
  have he : Fᶜ = ((τ ^ d).support : Set ((Q ℚ n).rootSet K)) := by ext; simp [F]
  have hsum := Set.ncard_add_ncard_compl F
  rw [he, Set.ncard_coe_finset, hcard] at hsum
  change h.natDegree ≤ F.ncard at hfix
  have hmin := two_le_card_support_of_ne_one hne
  exact ⟨τ ^ d, Subgroup.pow_mem _ hτ d, card_support_eq_two.mp (by omega)⟩

/-- A three-prime criterion for the full symmetric group, independent
of any irreducibility theorem. The third prime rules out a fixed letter. -/
theorem symmetric_of_frobenius {n p q s : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact s.Prime]
    (hn : 3 ≤ n) (hp : LongWitness p n) (hq : SwapWitness q n)
    (hr : IsCoprime (Q (ZMod s) n) (X^s - X)) : image (Q ℚ n) = ⊤ := by
  classical
  let K := (Q ℚ n).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal (Q ℚ n)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits (Q ℚ n)⟩
  have hs := Q_separable_of_mod hq.1
  have hcard : Nat.card ((Q ℚ n).rootSet K) = n := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := K) hs
      (SplittingField.splits (Q ℚ n))).trans (Q_monic n).2
  obtain ⟨σ,hσ,hc,hlen⟩ := group_long_cycle hn hs hcard hp
  obtain ⟨δ,hδ,hd⟩ := group_derangement (K := K) hs hr
  obtain ⟨τ,hτ,ht⟩ := group_swap hs hcard hq
  have := transitive_with_derangement hσ hc hlen hδ hd
  exact subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
    (primitive_of_one_fixed_cycle (G := (Gal.galActionHom (Q ℚ n) K).range) hσ hc hlen) τ ht hτ

end

end TaylorGalois.Catalan
