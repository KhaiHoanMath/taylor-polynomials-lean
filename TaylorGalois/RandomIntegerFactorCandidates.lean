import TaylorGalois.RandomSparseUniqueness
import TaylorGalois.RandomRationalFactorEvents
import TaylorGalois.OdlyzkoPoonen.Polynomial.BoundedMonicFamily

/-!
# Finite candidate sets for small integer factors of interval samples

Cauchy's bound and the root-product formula bound all coefficients of a
monic divisor of degree d by (L+2)^d. Thus the possible factors of degree at
most D lie in an explicit finite set independent of the sampled length.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

private theorem norm_coeff_prod_roots_le {B : ℝ} (hB : 0≤B) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, ‖z‖≤B) (j : ℕ) :
    ‖((s.map (fun z => X-C z)).prod).coeff j‖ ≤ (B+1)^s.card := by
  revert hs j
  induction s using Multiset.induction_on with
  | empty =>
      intro _ j
      simp only [Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,pow_zero,coeff_one]
      split_ifs <;> norm_num
  | @cons z s ih =>
      intro hs j
      have hz := hs z (Multiset.mem_cons_self z s)
      have hrest : ∀ w ∈ s, ‖w‖≤B := fun w hw => hs w (Multiset.mem_cons_of_mem hw)
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ]
      apply (OdlyzkoPoonen.norm_coeff_mul_X_sub_C_le (by positivity) (ih hrest) z j).trans
      nlinarith [pow_nonneg (by linarith : 0≤B+1) s.card]

/-- Uniform coefficient bound, including the deterministic monic coefficient. -/
theorem monicPolynomial_coeff_norm_le {L n : ℕ} (hL : 1≤L)
    (a : Fin n → Fin L) (i : ℕ) :
    ‖((monicPolynomial (R := ℤ) a).coeff i : ℂ)‖ ≤ (L:ℝ) := by
  by_cases hi : i<n
  · rw [monicPolynomial_coeff_lt a ⟨i,hi⟩]
    have hh : (a ⟨i,hi⟩).val+1≤L := (a ⟨i,hi⟩).isLt
    norm_cast
  · by_cases he : i=n
    · subst i
      have hh := (monicPolynomial_monic (R := ℤ) a).coeff_natDegree
      simp only [monicPolynomial_natDegree] at hh
      rw [hh,Int.cast_one,norm_one]
      exact_mod_cast hL
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [monicPolynomial_natDegree]; omega),
        Int.cast_zero,norm_zero]
      positivity

/-- A monic divisor has coefficients bounded solely by its degree and the
coefficient alphabet. -/
theorem monic_integer_factor_coeff_bound {L n : ℕ} (hL : 1≤L)
    (a : Fin n → Fin L) {J : ℤ[X]} (hJ : J.Monic)
    (hdvd : J ∣ monicPolynomial (R := ℤ) a) (i : ℕ) :
    |J.coeff i| ≤ ((L+2 : ℕ):ℤ)^J.natDegree := by
  let f := J.map (Int.castRingHom ℂ)
  have hm : f.Monic := hJ.map _
  have hr : ∀ z ∈ f.roots, ‖z‖≤(L:ℝ)+1 := by
    intro z hz
    have hh := ((mem_roots hm.ne_zero).mp hz).dvd
      (Polynomial.map_dvd (Int.castRingHom ℂ) hdvd)
    exact (integer_root_norm_lt (monicPolynomial_monic (R := ℤ) a).ne_zero
      (Nat.cast_nonneg L) (monicPolynomial_coeff_norm_le hL a) hh).le
  have hprod := norm_coeff_prod_roots_le (by positivity : 0≤(L:ℝ)+1) f.roots hr i
  rw [← (IsAlgClosed.splits f).eq_prod_roots_of_monic hm,
    IsAlgClosed.card_roots_eq_natDegree] at hprod
  simp only [f,coeff_map,hJ.natDegree_map] at hprod
  rw [eq_intCast,Complex.norm_intCast] at hprod
  have hcast : (L:ℝ)+1+1=((L+2:ℕ):ℝ) := by push_cast; ring
  rw [hcast] at hprod
  exact_mod_cast hprod

/-- A nonzero coefficient at zero excludes the factor X. -/
theorem monicPolynomial_coeff_zero_ne_zero {L n : ℕ} (a : Fin n → Fin L) :
    (monicPolynomial (R := ℤ) a).coeff 0≠0 := by
  cases n with
  | zero => simp [monicPolynomial]
  | succ n =>
      rw [monicPolynomial_coeff_lt a ⟨0,by omega⟩]
      have := (a ⟨0,by omega⟩).isLt
      omega

/-- Explicit candidate family for monic nonconstant factors of degree ≤ D. -/
def integerFactorCandidates (L D : ℕ) : Finset ℤ[X] :=
  (Icc 1 D).biUnion (fun d => OdlyzkoPoonen.boundedMonicFamily d ((L+2)^d))

theorem monic_integer_factor_mem_candidates {L n D : ℕ} (hL : 1≤L)
    (a : Fin n → Fin L) {J : ℤ[X]} (hJ : J.Monic)
    (hdvd : J ∣ monicPolynomial (R := ℤ) a) (hpos : 1≤J.natDegree)
    (hD : J.natDegree≤D) : J ∈ integerFactorCandidates L D := by
  apply mem_biUnion.mpr
  refine ⟨J.natDegree,mem_Icc.mpr ⟨hpos,hD⟩,?_⟩
  apply OdlyzkoPoonen.mem_boundedMonicFamily_of_coeff_bound hJ rfl
  intro j _
  simpa only [Nat.cast_pow] using monic_integer_factor_coeff_bound hL a hJ hdvd j

theorem card_integerFactorCandidates_le (L D : ℕ) :
    (integerFactorCandidates L D).card ≤ ∑ d ∈ Icc 1 D, (2*(L+2)^d+1)^d := by
  exact card_biUnion_le.trans (sum_le_sum fun d _ =>
    OdlyzkoPoonen.card_boundedMonicFamily_le d ((L+2)^d))

/-- An elementary exponential bound for the candidate count. -/
theorem card_integerFactorCandidates_le_exp {L : ℕ} (hL : 1≤L) (D : ℕ) :
    ((integerFactorCandidates L D).card:ℝ) ≤
      Real.exp ((1+2*Real.log ((L:ℝ)+2))*(D:ℝ)^2) := by
  have hbase : (1:ℝ)≤(L:ℝ)+2 := by nlinarith [show (0:ℝ)≤L from Nat.cast_nonneg L]
  have hlog : 0≤Real.log ((L:ℝ)+2) := Real.log_nonneg hbase
  have hterm (d : ℕ) (hd : d ∈ Icc 1 D) :
      (2*((L:ℝ)+2)^d+1)^d ≤ Real.exp (2*Real.log ((L:ℝ)+2)*(D:ℝ)^2) := by
    have hd1 := (mem_Icc.mp hd).1
    have hdD := (mem_Icc.mp hd).2
    have hp : (1:ℝ)≤((L:ℝ)+2)^d := one_le_pow₀ hbase
    have hbound' : 2*((L:ℝ)+2)^d+1 ≤ ((L:ℝ)+2)^(d+1) := by
      have hL1 : (1:ℝ)≤L := by exact_mod_cast hL
      rw [pow_succ]
      nlinarith
    calc
      _ ≤ (((L:ℝ)+2)^(d+1))^d := pow_le_pow_left₀ (by positivity) hbound' d
      _ = Real.exp (((d+1)*d:ℕ)*Real.log ((L:ℝ)+2)) := by
        rw [← pow_mul,Real.exp_nat_mul,Real.exp_log (by positivity)]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hdr : (d:ℝ)≤D := by exact_mod_cast hdD
        have hd1r : (1:ℝ)≤d := by exact_mod_cast hd1
        have hsquare := mul_le_mul hdr hdr (Nat.cast_nonneg d) (Nat.cast_nonneg D)
        push_cast
        have hexp : ((d:ℝ)+1)*(d:ℝ)≤2*(D:ℝ)^2 := by nlinarith
        have hh := mul_le_mul_of_nonneg_right hexp hlog
        nlinarith
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (2*((L:ℝ)+2)^d+1)^d := by
      exact_mod_cast card_integerFactorCandidates_le L D
    _ ≤ ∑ _d ∈ Icc 1 D, Real.exp (2*Real.log ((L:ℝ)+2)*(D:ℝ)^2) :=
      sum_le_sum hterm
    _ = (D:ℝ)*Real.exp (2*Real.log ((L:ℝ)+2)*(D:ℝ)^2) := by simp
    _ ≤ Real.exp ((D:ℝ)^2)*Real.exp (2*Real.log ((L:ℝ)+2)*(D:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (by nlinarith [sq_nonneg ((D:ℝ)-1)] : (D:ℝ)≤(D:ℝ)^2+1).trans
        (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end TaylorGalois.RandomPolynomial
