import TaylorGalois.CatalanBlocks
import TaylorGalois.CatalanArithmetic
import TaylorGalois.Primes
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Congruences for integral factors of reciprocal Catalan sections

For a monic factor with nonzero constant term modulo a prime in the window,
Frobenius acts on all the roots by reflection about 2. We apply this once
to their sum and once to their product.
-/

open Polynomial Finset

namespace TaylorGalois.Catalan.Seki
noncomputable section

/-- Degree times two minus the sum of the roots. -/
def defect (F : ℤ[X]) : ℤ := 2 * F.natDegree + F.nextCoeff

/-- Difference between the products of the reflected roots and of the roots. -/
def gap (F : ℤ[X]) : ℤ := F.eval 4 - (-1)^F.natDegree * F.coeff 0

variable {n p m : ℕ} {F G : ℤ[X]} {K : Type*} [Field K]

theorem exists_block {f : K[X]} (hf : f.Monic) (hs : f.Splits) :
    ∃ m : ℕ, ∃ x : Fin m → K, f = block x := by
  let l := f.roots.toList
  refine ⟨l.length, l.get, ?_⟩
  have hl : f.roots = univ.val.map l.get := by
    rw [Fin.univ_val_map, List.ofFn_get]
    exact (Multiset.coe_toList _).symm
  rw [hs.eq_prod_roots_of_monic hf, hl, Multiset.map_map]
  rfl

theorem block_formulas {φ : ℤ →+* K} (hm : F.Monic)
    {x : Fin m → K} (he : F.map φ = block x) :
    F.natDegree = m ∧ (F.nextCoeff : K) = -tr x ∧
    (((-1)^F.natDegree * F.coeff 0 : ℤ) : K) = ∏ i, x i ∧
    ((F.eval 4 : ℤ) : K) = ∏ i, (4 - x i) := by
  have hd : F.natDegree = m := by rw [← hm.natDegree_map φ, he, block_degree, Fintype.card_fin]
  refine ⟨hd, ?_, ?_, ?_⟩
  · have h := nextCoeff_map_eq_of_isUnit_leadingCoeff φ (show IsUnit F.leadingCoeff by
      rw [hm.leadingCoeff]; exact isUnit_one)
    rw [he, block_next, eq_intCast] at h
    exact h.symm
  · have hz : (F.coeff 0 : K) = ∏ i, -x i := by
      rw [← eq_intCast φ, ← coeff_map, he, coeff_zero_eq_eval_zero, block, eval_prod]
      simp
    push_cast
    rw [hd, hz, prod_neg, card_univ, Fintype.card_fin, ← mul_assoc,
      pow_mul_pow_eq_one _ (by simp), one_mul]
  · have h := eval_map_apply (p := F) φ 4
    rw [he, block, map_ofNat, eval_prod, eq_intCast] at h
    simpa using h.symm

theorem block_roots {φ : ℤ →+* K} (hd : F ∣ Q ℤ n)
    {x : Fin m → K} (he : F.map φ = block x) (i : Fin m) : (Q K n).IsRoot (x i) := by
  apply (root_block x i).dvd
  rw [← he, ← map_Q φ]
  exact Polynomial.map_dvd φ hd

private theorem congruences_of_splits [CharP K p] [Fact p.Prime]
    (hn : n+1 < p) (hu : p ≤ 2*n) (hm : F.Monic) (hd : F ∣ Q ℤ n)
    (hz : ¬ (p : ℤ) ∣ F.coeff 0) (φ : ℤ →+* K) (hs : (F.map φ).Splits) :
    (p : ℤ) ∣ defect F ∧ (p : ℤ) ∣ gap F := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have h2 : (2 : K) ≠ 0 := by
    simpa using cast_ne_zero (R := K) (m := 2) (by decide) (by omega : 2 < p)
  obtain ⟨m, x, he⟩ := exists_block (hm.map φ) hs
  obtain ⟨hdeg, hnext, hzero, hfour⟩ := block_formulas hm he
  have h0 : (block x).coeff 0 ≠ 0 := by
    rw [← he, coeff_map, eq_intCast]
    exact mt (CharP.intCast_eq_zero_iff K p _).mp hz
  have hr : ∀ i, frobenius K p (x i) = 4 - x i := fun i ↦
    root_frobenius hk (by omega : k ≤ n) hn (nonzero_of_constant h0 i) (block_roots hd he i)
  constructor
  · have ht : tr x = (m : K)*4 - tr x := by
      calc
        tr x = frobenius K p (tr x) := by rw [← neg_neg (tr x), ← hnext, map_neg, map_intCast]
        _ = _ := by simp [tr, hr, sum_sub_distrib, nsmul_eq_mul]
    rw [← CharP.intCast_eq_zero_iff K p, defect]
    push_cast
    rw [hdeg, hnext]
    apply mul_left_cancel₀ h2
    linear_combination -ht
  · rw [← CharP.intCast_eq_zero_iff K p, gap, Int.cast_sub, sub_eq_zero, hfour]
    conv_rhs => rw [← map_intCast (frobenius K p), hzero, map_prod]
    simp only [hr]

theorem congruences (hp : p.Prime) (hn : n+1 < p) (hu : p ≤ 2*n)
    (hm : F.Monic) (hd : F ∣ Q ℤ n) (hz : ¬ (p : ℤ) ∣ F.coeff 0) :
    (p : ℤ) ∣ defect F ∧ (p : ℤ) ∣ gap F := by
  let : Fact p.Prime := ⟨hp⟩
  let f := F.map (Int.castRingHom (ZMod p))
  let K := f.SplittingField
  let : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
  apply congruences_of_splits hn hu hm hd hz
    ((algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)))
  rw [← Polynomial.map_map]
  exact SplittingField.splits f


open TaylorGalois.Primes

theorem degree_add (hF : F.Monic) (hG : G.Monic) (h : Q ℤ n = F * G) :
    F.natDegree + G.natDegree = n := by
  rw [← natDegree_mul hF.ne_zero hG.ne_zero, ← h, (Q_monic n).2]

theorem defect_add (hn : 0 < n) (hF : F.Monic) (hG : G.Monic) (h : Q ℤ n = F * G) :
    defect F + defect G = 2 * n + 1 := by
  have hnext : (Q ℤ n).nextCoeff = 1 := by
    rw [Polynomial.nextCoeff, (Q_monic n).2, if_neg hn.ne', coeff_Q hn, c_one, Nat.cast_one]
  rw [h, hF.nextCoeff_mul hG] at hnext
  unfold defect
  rw [← degree_add hF hG h, Nat.cast_add]
  linear_combination hnext

theorem constant_eq (h : Q ℤ n = F * G) : F.coeff 0 * G.coeff 0 = (c n : ℤ) := by
  have hc := coeff_Q (R := ℤ) (le_refl n)
  rwa [Nat.sub_self, h, mul_coeff_zero] at hc

theorem constant_ne_zero (h : Q ℤ n = F * G) : F.coeff 0 ≠ 0 ∧ G.coeff 0 ≠ 0 := by
  rw [← mul_ne_zero_iff, constant_eq h]
  exact Int.natCast_ne_zero.mpr (c_pos n).ne'

private theorem constant_not_both (hp : p.Prime) (hn : n+1 < p) (hu : p ≤ 2*n)
    (h : Q ℤ n = F * G) (hf : (p : ℤ) ∣ F.coeff 0) : ¬ (p : ℤ) ∣ G.coeff 0 := by
  intro hg
  apply (c_dvd_once hp hn hu).2
  rw [sq, ← constant_eq h]
  exact mul_dvd_mul hf hg

private theorem window_dvd {a : ℤ}
    (h : ∀ p : ℕ, p.Prime → n+1 < p → p ≤ 2*n → (p : ℤ) ∣ a) :
    (∏ p ∈ window n, p) ∣ a.natAbs := by
  rw [← Int.natCast_dvd, Nat.cast_prod]
  apply prod_dvd_of_coprime
  · intro i hi j hj hij
    exact ((Nat.coprime_primes (mem_filter.mp hi).2 (mem_filter.mp hj).2).mpr hij).isCoprime
  · intro p hp
    obtain ⟨hpi, hp⟩ := mem_filter.mp hp
    exact h p hp (mem_Ioc.mp hpi).1 (mem_Ioc.mp hpi).2

/-- Every prime in the window must annihilate the defect of at least one factor. -/
theorem window_dvd_defects (hF : F.Monic) (hG : G.Monic) (h : Q ℤ n = F * G) :
    (∏ p ∈ window n, p) ∣ (defect F * defect G).natAbs := by
  apply window_dvd
  intro p hp hn hu
  by_cases hf : (p : ℤ) ∣ F.coeff 0
  · have hg := constant_not_both hp hn hu h hf
    exact dvd_mul_of_dvd_right (congruences hp hn hu hG (h ▸ dvd_mul_left G F) hg).1 _
  · exact dvd_mul_of_dvd_left (congruences hp hn hu hF (h ▸ dvd_mul_right F G) hf).1 _

/-- If one defect vanishes, it is the *same* factor which has nonzero constant
coefficient modulo every prime in the window. -/
theorem window_dvd_of_defect_eq_zero (hF : F.Monic) (hG : G.Monic) (h : Q ℤ n = F * G)
    (hzero : defect F = 0) :
    (∏ p ∈ window n, p) ∣ (G.coeff 0).natAbs ∧ (∏ p ∈ window n, p) ∣ (gap F).natAbs := by
  have aux : ∀ p : ℕ, p.Prime → n+1 < p → p ≤ 2*n →
      (p : ℤ) ∣ G.coeff 0 ∧ (p : ℤ) ∣ gap F := by
    intro p hp hn hu
    have hg : (p : ℤ) ∣ G.coeff 0 := by
      by_contra hgn
      have hd := (congruences hp hn hu hG (h ▸ dvd_mul_left G F) hgn).1
      have he := defect_add (by omega) hF hG h
      rw [hzero, zero_add] at he
      rw [he] at hd
      have hpn : p ∣ 2*n+1 := by exact_mod_cast hd
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hpn (by omega)
      omega
    have hf := mt (constant_not_both hp hn hu h) (not_not.mpr hg)
    exact ⟨hg, (congruences hp hn hu hF (h ▸ dvd_mul_right F G) hf).2⟩
  exact ⟨window_dvd fun p hp hn hu ↦ (aux p hp hn hu).1,
    window_dvd fun p hp hn hu ↦ (aux p hp hn hu).2⟩

end
end TaylorGalois.Catalan.Seki
