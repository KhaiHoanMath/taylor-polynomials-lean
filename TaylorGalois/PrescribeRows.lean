import TaylorGalois.PrescribeSparse
import TaylorGalois.HutchinsonStage

/-!
# Applying the specialization lemma to rows of reversed sections

The exponent p can be chosen simultaneously as n factorial. The
translated curves then share the same rational specialization parameter.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset
open TaylorGalois.Hutchinson.Morse

private theorem derivative_mul_C {P : ℂ[X]} {c : ℂ} :
    (P*C c).derivative = P.derivative*C c := by
  rw [derivative_mul,derivative_C,mul_zero,add_zero]

private theorem sparse_unnormalized {g h : ℚ[X]} {b : Prop} [Decidable b]
    {p m : ℕ} (hd : 2 ≤ g.natDegree)
    (hs : SimpleZeros (g.map (algebraMap ℚ ℂ))) (hh : h.eval 0 = 0) (hh' : h ≠ 0)
    (hb : m * g.natDegree = p * h.natDegree) (hp : 0 < p) (hm : 0 < m)
    (hc : CriticalSeparation (g.map (algebraMap ℚ ℂ)) (h.map (algebraMap ℚ ℂ)) b)
    (hpt : b → h = g ∧ m = p) :
    Sparse (fun k : ℕ => ¬ Irreducible (translated g h b p k)) := by
  let c := g.leadingCoeff⁻¹
  let φ := algebraMap ℚ ℂ
  have hg : g ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by omega)
  have hu : IsUnit c := isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg))
  have hne : φ c ≠ 0 := (hu.map φ).ne_zero
  have h₁ : SimpleZeros ((g * C c).map φ) := by
    intro x hx
    rw [Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C] at hx
    rw [Polynomial.map_mul,Polynomial.map_C,derivative_mul_C,eval_mul,eval_C]
    exact mul_ne_zero (hs x ((mul_eq_zero.mp hx).resolve_right hne)) hne
  have h₂ : CriticalSeparation ((g * C c).map φ) ((h * C c).map φ) b := by
    intro y z he hy hz
    simp only [Polynomial.map_mul,Polynomial.map_C,derivative_mul_C,eval_mul,eval_C] at he hy hz ⊢
    have h := hc y z (mul_right_cancel₀ hne he) ((mul_eq_zero.mp hy).resolve_right hne)
      ((mul_eq_zero.mp hz).resolve_right hne)
    exact ⟨h.1,h.2.1,mul_ne_zero h.2.2 hne⟩
  have h₃ : b → h * C c = g * C c ∧ m = p :=
    fun ht => ⟨by rw [(hpt ht).1],(hpt ht).2⟩
  have H := sparse_translated (g:=g*C c) (h:=h*C c)
    (monic_mul_leadingCoeff_inv hg) (by rwa [natDegree_mul_C_of_isUnit hu]) h₁
    (by simp [hh]) (mul_ne_zero hh' (hu.map C).ne_zero)
    (by rwa [natDegree_mul_C_of_isUnit hu,natDegree_mul_C_of_isUnit hu]) hp hm h₂ h₃
  apply H.mono
  intro k hk hrr
  apply hk
  rw [← irreducible_mul_isUnit (hu.map C)]
  have he : translated g h b p k * C c = translated (g*C c) (h*C c) b p k := by
    apply mul_right_cancel₀ (diagonal_monic b (-((k:ℚ)⁻¹^p))).ne_zero
    rw [mul_right_comm,translated_mul (fun h => (hpt h).1),translated_mul (fun h => (h₃ h).1),
      eval_mul,eval_C,sub_mul,map_mul]
  rwa [he]

/-- The rational form of the reversed row before adjoining the new term. -/
def row (a : ℕ → ℚ) (r : ℕ) : ℕ → ℚ[X]
  | 0 => 0
  | d+1 => (row a r d + C (a (r+d))) * X

@[simp] theorem map_row (a : ℕ → ℚ) (r d : ℕ) :
    (row a r d).map (algebraMap ℚ ℂ) = reversal a r d := by
  induction d with
  | zero => simp [row,reversal]
  | succ d ih =>
    rw [row,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_add,Polynomial.map_C,ih,reversal]
    rfl

@[simp] theorem row_zero (a : ℕ → ℚ) (r d : ℕ) : (row a r d).eval 0 = 0 := by
  cases d <;> simp [row]

theorem row_degree {a : ℕ → ℚ} {r : ℕ} (ha : a r ≠ 0) (d : ℕ) :
    (row a r d).natDegree = d := by
  rw [← natDegree_map (f:=algebraMap ℚ ℂ),map_row,reversal_degree ha]

theorem row_agree {a b : ℕ → ℚ} {n : ℕ} (hab : ∀ i < n, b i = a i)
    (r d : ℕ) (hd : r + d ≤ n) : row b r d = row a r d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [row,row,ih (by omega),hab (r+d) (by omega)]

theorem stage_agree {a b : ℕ → ℚ} {n : ℕ} (hab : ∀ i < n+1, b i = a i) :
    Stage n b ↔ Stage n a := by
  have hre (r d : ℕ) (hd : r + d ≤ n+1) : reversal b r d = reversal a r d := by
    rw [← map_row,row_agree hab r d hd,map_row]
  have he₀ : old b n = old a n := by
    funext i
    exact hre i.val (n-i.val) (by omega)
  have he₁ : nextRow b n = nextRow a n := by
    funext i
    exact hre i.val (n+1-i.val) (by omega)
  rw [Stage,Stage,he₀,he₁,hab n (by omega)]

theorem next_simple {a : ℕ → ℚ} {n : ℕ} (ha : a n ≠ 0)
    (hs : Stage n a) (i : Fin n) : SimpleZeros (nextRow a n i) := by
  have he : nextRow a n i = (old a n i + C (a n : ℂ))*X := by
    rw [nextRow,show n+1-i.val = n-i.val+1 by omega,reversal,
      show i.val + (n-i.val) = n by omega,old]
  have h₀ : (old a n i).eval 0 = 0 := by
    rw [old,← map_row,← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,row_zero,map_zero]
  intro x hx
  rw [he,eval_mul,eval_X] at hx
  rw [he,derivative_mul,derivative_X,eval_add,eval_mul,eval_X,mul_one]
  by_cases hz : x = 0
  · simp [hz,eval_add,h₀,ha]
  · have h := (mul_eq_zero.mp hx).resolve_right hz
    rw [h,add_zero]
    exact mul_ne_zero (hs.1.1 i x h) hz

private theorem second_ne {f : ℂ[X]} (hm : IsMorse f) {y : ℂ} (hy : f.derivative.eval y = 0) :
    f.derivative.derivative.eval y ≠ 0 := by
  intro hh
  have hn : f.derivative ≠ 0 := derivative_ne_zero.mpr
    (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hm.degree_ge))
  have h := (one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨hy,hh⟩
  rw [← count_roots] at h
  exact (Multiset.nodup_iff_count_le_one.mp hm.distinct y).not_gt h

theorem next_critical {a : ℕ → ℚ} {n : ℕ} (hs : Stage n a)
    (i j : Fin n) : CriticalSeparation (nextRow a n i) (nextRow a n j) (i.val = j.val) := by
  intro y z he hy hz
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (hs.2.2 hn) (show (nextRow a n i).eval y ∈
      criticalValues (nextRow a n i) from ⟨y,hy,rfl⟩) ⟨z,hz,he.symm⟩
  subst j
  exact ⟨rfl,(hs.2.1 i).inj _ _ hy hz he,second_ne (hs.2.1 i) hy⟩

/-- Irreducible specializations for any reversed row, with the
prescribed linear factor removed from the full section. -/
theorem sparse_row {a : ℕ → ℚ} {n : ℕ} (hn : 2 ≤ n) (ha : ∀ i < n+1, 0 < a i)
    (hs : Stage n a) (r : ℕ) (hr : r < n) :
    Sparse (fun k : ℕ => ¬ Irreducible (translated (row a r (n+1-r)) (row a 0 (n+1))
      (r=0) (n+1).factorial k)) := by
  let p := (n+1).factorial
  obtain ⟨q,hq⟩ := Nat.dvd_factorial (show 0 < n+1-r by omega) (by omega : n+1-r ≤ n+1)
  let m := q * (n+1)
  have hp : 0 < p := Nat.factorial_pos _
  have hm : 0 < m := by
    have hq' : 0 < q := by
      by_contra! hh
      have h := Nat.eq_zero_of_le_zero hh
      rw [h,mul_zero] at hq
      exact hp.ne' hq
    exact Nat.mul_pos hq' (Nat.succ_pos _)
  have hd := row_degree (ha r (by omega)).ne' (n+1-r)
  have hd' := row_degree (ha 0 (by omega)).ne' (n+1)
  have hb : m * (row a r (n+1-r)).natDegree = p * (row a 0 (n+1)).natDegree := by
    rw [hd,hd']
    unfold m p
    rw [hq]
    ring
  refine sparse_unnormalized (by omega) ?_ (row_zero _ _ _)
    (ne_zero_of_natDegree_gt (n:=0) (by omega)) hb hp hm ?_ ?_
  · rw [map_row]
    exact next_simple (ha n (by omega)).ne' hs ⟨r,hr⟩
  · rw [map_row,map_row]
    exact next_critical hs ⟨r,hr⟩ ⟨0,by omega⟩
  · intro he
    subst r
    refine ⟨rfl,?_⟩
    unfold m
    rw [hq,Nat.sub_zero,mul_comm]

end TaylorGalois.Prescription.Specialization
