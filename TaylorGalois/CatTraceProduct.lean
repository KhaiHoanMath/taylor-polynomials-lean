import TaylorGalois.PermutationBlocks
import TaylorGalois.CatalanBounds

/-!
# A product over translates of a block

The two possible local trace values suggest one invariant product indexed
by all translates of the block. This file proves it is invariant and
nonzero when the total trace is `-1`. We also bound its complex norm.
-/

open Finset MulAction
open scoped Pointwise Classical
noncomputable section
namespace TaylorGalois.Catalan.TraceProduct

variable {α G R : Type*} [Fintype α] [Group G] [MulAction G α] [CommRing R]
  {B : Set α} {u : α → R} {m n : ℕ}

def trace (u : α → R) (T : Set α) : R := ∑ i ∈ T.toFinset, u i

def factor (m n : ℕ) (x : R) : R := x * (x - 2*(m:R) + (2*(n:R)+1))

def product (G : Type*) [Group G] [MulAction G α] (u : α → R) (B : Set α) (n : ℕ) : R :=
  ∏ T ∈ (orbit G B).toFinset, factor B.ncard n (trace u T)

omit [Fintype α] in
theorem cover [IsPretransitive G α] (hB : B.Nonempty) (x : α) : ∃ g : G, x ∈ g • B := by
  obtain ⟨b,hb⟩ := hB
  obtain ⟨g,hg⟩ := exists_smul_eq G b x
  exact ⟨g,hg ▸ Set.smul_mem_smul_set hb⟩

theorem total [IsPretransitive G α] (hB : IsBlock G B) (hne : B.Nonempty) (u : α → R) :
    ∑ T ∈ (orbit G B).toFinset, trace u T = ∑ i, u i := by
  let t (T : Set α) := T.toFinset
  have hu : (orbit G B).toFinset.biUnion t = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨g,hg⟩ := cover (G := G) hne i
    exact mem_biUnion.mpr ⟨g • B, Set.mem_toFinset.mpr ⟨g,rfl⟩,Set.mem_toFinset.mpr hg⟩
  have hd : (↑(orbit G B).toFinset : Set (Set α)).PairwiseDisjoint t := by
    have hd' : (orbit G B).PairwiseDisjoint id := isBlock_iff_pairwiseDisjoint_range_smul.mp hB
    intro S hS T hT h
    apply disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hd' (Set.mem_toFinset.mp hS) (Set.mem_toFinset.mp hT) h)
      (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
  exact (sum_biUnion (f := u) hd).symm.trans (by rw [hu])

theorem trace_action {σ : R →+* R} {g : G} (h : ∀ i, σ (u i) = u (g • i)) (T : Set α) :
    σ (trace u T) = trace u (g • T) := by
  rw [trace,map_sum,trace]
  apply sum_bij (fun i _ => g • i)
  · intro i hi
    exact Set.mem_toFinset.mpr (Set.smul_mem_smul_set (Set.mem_toFinset.mp hi))
  · exact fun _ _ _ _ e => MulAction.injective g e
  · intro i hi
    refine ⟨g⁻¹ • i, Set.mem_toFinset.mpr ?_, smul_inv_smul g i⟩
    rw [← Set.smul_mem_smul_set_iff (a := g), smul_inv_smul]
    exact Set.mem_toFinset.mp hi
  · exact fun i _ => h i

theorem invariant {σ : R →+* R} {g : G} (h : ∀ i, σ (u i) = u (g • i))
    (B : Set α) (n : ℕ) : σ (product G u B n) = product G u B n := by
  rw [product, map_prod]
  refine prod_bij (fun T _ => g • T) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨k,rfl⟩ := Set.mem_toFinset.mp hT
    exact Set.mem_toFinset.mpr ⟨g*k,mul_smul g k B⟩
  · exact fun _ _ _ _ e => MulAction.injective g e
  · intro T hT
    obtain ⟨k,rfl⟩ := Set.mem_toFinset.mp hT
    exact ⟨(g⁻¹*k) • B, Set.mem_toFinset.mpr ⟨_,rfl⟩,by rw [← mul_smul,mul_inv_cancel_left]⟩
  · intro T _
    simp only [factor,map_mul,map_add,map_sub,map_natCast,map_ofNat,map_one,trace_action h]

private theorem trace_not_constant [IsPretransitive G α] [CharZero R]
    (hB : IsBlock G B) (hne : B.Nonempty)
    (act : ∀ g : G, ∃ σ : R →+* R, ∀ i, σ (u i) = u (g • i))
    (hs : ∑ i, u i = -1) {T : Set α} (hT : T ∈ orbit G B)
    {z : ℤ} (hz : z ≠ -1) : trace u T ≠ (z:R) := by
  intro ht
  have ha (U : Set α) (hU : U ∈ (orbit G B).toFinset) : trace u U = (z:R) := by
    have hU' := Set.mem_toFinset.mp hU
    rw [← orbit_eq_iff.mpr hT] at hU'
    obtain ⟨g,rfl⟩ := hU'
    obtain ⟨σ,hσ⟩ := act g
    rw [← trace_action hσ, ht, map_intCast]
  have he := (total hB hne u).trans hs
  rw [sum_congr rfl ha, sum_const,nsmul_eq_mul] at he
  let r := (orbit G B).toFinset.card
  have he' : (r:ℤ)*z = -1 := by exact_mod_cast he
  have hr : 1 ≤ (r:ℤ) := by
    have hr' : 0 < r := card_pos.mpr ⟨T,Set.mem_toFinset.mpr hT⟩
    omega
  rcases lt_or_gt_of_ne hz with h | h
  · nlinarith
  · have h0 : 0 ≤ z := by omega
    linarith [mul_nonneg (show (0:ℤ) ≤ r by omega) h0]

theorem product_ne_zero [IsPretransitive G α] [CharZero R] [IsDomain R]
    (hB : IsBlock G B) (hne : B.Nonempty) (hm : B.ncard < n)
    (act : ∀ g : G, ∃ σ : R →+* R, ∀ i, σ (u i) = u (g • i))
    (hs : ∑ i, u i = -1) : product G u B n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro T hT
  have ht := @trace_not_constant α G R _ _ _ _ B u _ _ hB hne act hs T (Set.mem_toFinset.mp hT)
  apply mul_ne_zero
  · simpa using ht (z := 0) (by decide)
  · intro h
    apply ht (z := 2*(B.ncard:ℤ)-(2*(n:ℤ)+1)) (by omega)
    push_cast
    linear_combination h

theorem product_mem {P : Ideal R} {g : G}
    (h : trace u (g • B) ∈ P ∨
      trace u (g • B) - 2*(B.ncard:R) + (2*(n:R)+1) ∈ P) :
    product G u B n ∈ P := by
  have hf : factor B.ncard n (trace u (g • B)) ∈ P := by
    rcases h with h|h
    · exact P.mul_mem_right _ h
    · exact P.mul_mem_left _ h
  exact P.mem_of_dvd (dvd_prod_of_mem _ (Set.mem_toFinset.mpr ⟨g,rfl⟩)) hf

private theorem factor_bound (φ : R →+* ℂ) (hn : 1 ≤ n) (hm : m ≤ n)
    {x : R} (hx : ‖φ x‖ ≤ 4*n) :
    ‖φ (factor m n x)‖ ≤ (4*(n:ℝ))*(9*n) := by
  rw [factor,map_mul,norm_mul]
  apply mul_le_mul hx _ (norm_nonneg _) (by positivity)
  rw [map_add,map_sub,map_add,map_mul,map_mul,map_natCast,map_natCast,map_ofNat,map_one]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_add_le _ _)).trans ?_)
  simp only [norm_mul, Complex.norm_natCast, norm_one, Complex.norm_ofNat]
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hn, (Nat.cast_le (α := ℝ)).mpr hm]

theorem product_bound [IsPretransitive G α] (φ : R →+* ℂ)
    (hn : 1 ≤ n) (hc : Nat.card α = n) (hB : IsBlock G B) (hne : B.Nonempty)
    (hm : B.ncard < n) (hl : 10*Nat.log 2 n ≤ B.ncard)
    (hu : ∀ i, ‖φ (u i)‖ ≤ 4) {z : ℤ} (hz : (z:R) = product G u B n) :
    z.natAbs ≤ 2^n := by
  let W := (orbit G B).toFinset
  have hw : B.ncard * W.card = n := by
    rw [show W.card = (orbit G B).ncard by
      rw [show W = (orbit G B).toFinset from rfl,Set.toFinset_card,← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]]
    exact (block_mul_orbit_card_of_cover hB (cover hne)).trans hc
  have hs (T : Set α) (hT : T ∈ W) : ‖φ (trace u T)‖ ≤ 4*(n:ℝ) := by
    have ht : T.toFinset.card = B.ncard := by
      obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp hT
      rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_smul_set]
    rw [trace,map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hu i).trans ?_)
    rw [sum_const,ht,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm.le) (by norm_num)
  have he := congrArg φ hz
  rw [map_intCast,product,map_prod] at he
  have hb : (z.natAbs:ℝ) ≤ (4*(n:ℝ)*(9*n))^W.card := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast,he,norm_prod]
    refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun T hT => factor_bound φ hn hm.le
      (hs T hT))).trans_eq ?_
    rw [prod_const]
  have hnat : z.natAbs ≤ (4*n*(9*n))^W.card := by exact_mod_cast hb
  have hbase : 4*n*(9*n) ≤ 2^B.ncard := by
    have hp := (Set.ncard_pos B.toFinite).mpr hne
    have hk := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ n by omega)
    have hu' := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    calc
      4*n*(9*n) = 36*(n^2) := by ring
      _ ≤ 2^6 * (2^(Nat.log 2 n + 1))^2 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hu' _)
      _ = 2^(6+(Nat.log 2 n+1)*2) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^B.ncard := Nat.pow_le_pow_right (by decide) (by omega)
  exact hnat.trans ((Nat.pow_le_pow_left hbase W.card).trans_eq (by rw [← pow_mul,hw]))

end TaylorGalois.Catalan.TraceProduct
