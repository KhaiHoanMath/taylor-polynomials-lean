import TaylorGalois.InertiaAll
import TaylorGalois.ReciprocalApplications

/-!
# Three translated witnesses for the unweighted half-integral row

Clearing the denominators before translation gives integer certificates.
At each witness the first edge after dividing the polynomial by the
chosen prime has height one and a prime horizontal length.
-/

namespace TaylorGalois.Reciprocal.Half
open Polynomial Finset Central Inertia

noncomputable abbrev H (n : ℕ) := row 1 2 n (fun _ => 1)

variable {n D p c : ℕ}

theorem degree (n : ℕ) : (H n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [H,row_coeff,if_neg hi.not_ge]
  rw [H,row_coeff,if_pos le_rfl]
  push_cast
  positivity

private def tr (D c i : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => tr D c i m + bin m i * (D/(2*m+1)) * c^(m-i)

private theorem tr_sum (i m : ℕ) :
    tr D c i m = ∑ r ∈ range m, r.choose i * (D/(2*r+1)) * c^(r-i) := by
  induction m with
  | zero => simp [tr]
  | succ m ih => rw [tr,sum_range_succ,ih,bin_eq]

private noncomputable def shift (D p c n : ℕ) : ℚ[X] :=
  C (p : ℚ)⁻¹ * C (D : ℚ) * taylor (c:ℚ) (H n)

private theorem shift_coeff (hd : ∀ r : Fin (n+1), 2*r.val+1 ∣ D) (i : ℕ) :
    (shift D p c n).coeff i = (tr D c i (n+1) : ℚ) / p := by
  rw [shift, mul_assoc, coeff_C_mul, coeff_C_mul, taylor_coeff, H, ← half_eq_row, tr_sum,
    map_sum, eval_finsetSum, Finset.mul_sum, Nat.cast_sum, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [hasseDeriv_monomial, eval_monomial, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_div (hd ⟨r, mem_range.mp hr⟩) (by positivity)]
  push_cast
  ring

private def Valid (D p c n : ℕ) : Prop :=
  (∀ r : Fin (n+1), 2*r.val+1 ∣ D) ∧ ¬p^2 ∣ tr D c 0 (n+1) ∧
    ¬p ∣ tr D c p (n+1) ∧ ∀ i : Fin p, p ∣ tr D c i.val (n+1)

private theorem edge (h : Valid D p c n) (hp : p.Prime) :
    LeftEdge p (shift D p c n) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp₀ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨hd,h₂,hp',h₁⟩ := h
  have h0 : tr D c 0 (n+1) ≠ 0 := fun he => h₂ (he.symm ▸ dvd_zero _)
  have hj : tr D c p (n+1) ≠ 0 := fun he => hp' (he.symm ▸ dvd_zero _)
  have hv (i : ℕ) (hi : tr D c i (n+1) ≠ 0) :
      padicValRat p ((shift D p c n).coeff i) =
        (padicValNat p (tr D c i (n+1)):ℤ) - 1 := by
    rw [shift_coeff hd, padicValRat.div (Nat.cast_ne_zero.mpr hi) hp₀,
      padicValRat.self hp.one_lt, padicValRat.of_nat]
  constructor
  · rw [shift_coeff hd]
    exact div_ne_zero (Nat.cast_ne_zero.mpr h0) hp₀
  · rw [hv 0 h0]
    have ht : 1 ≤ padicValNat p (tr D c 0 (n+1)) := one_le_padicValNat_of_dvd h0 (h₁ ⟨0,hp.pos⟩)
    have ht' := mt (padicValNat_dvd_iff_le (p := p) (n := 2) h0).mpr h₂
    omega
  · rw [shift_coeff hd]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hj) hp₀
  · rw [hv p hj, padicValNat.eq_zero_of_not_dvd hp']
    decide
  · intro i hi hc
    have hi' : tr D c i (n+1) ≠ 0 := by
      intro he
      simp [shift_coeff hd,he] at hc
    rw [hv i hi']
    rcases lt_or_gt_of_ne hi with hl|hl
    · have hv' : 1 ≤ padicValNat p (tr D c i (n+1)) :=
        one_le_padicValNat_of_dvd hi' (h₁ ⟨i,hl⟩)
      exact .inl (by omega)
    · exact .inr ⟨hl, by omega⟩

private theorem alternating_of_shift (h : Valid D p c n) (hp : p.Prime)
    (hl : n < 2*p) (hu : p+3 ≤ n) : alt (H n) ≤ image (H n) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let f := H n
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal f
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  have hd : f.natDegree = n := degree n
  have hi : Irreducible f := H_irreducible (by omega : 1 ≤ n)
  have hs : ((shift D p c n).map (algebraMap ℚ K)).Splits := by
    rw [shift, mul_assoc, Polynomial.map_mul, map_C, Polynomial.map_mul, map_C,
      taylor_apply, map_comp, Polynomial.map_add, map_X, map_C]
    exact (((SplittingField.splits f).comp_X_add_C _).C_mul _).C_mul _
  exact (gal_alternating_iff_large_prime_dvd (E := K) f hi hi.separable hp (by omega)
    (by omega)).mpr ((edge h hp).dvd_order K hs)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem alternating_shift (hn : n = 10 ∨ n = 12 ∨ n = 24) : alt (H n) ≤ image (H n) := by
  rcases hn with rfl|rfl|rfl
  · exact alternating_of_shift (D:=14549535) (p:=7) (c:=4)
      (by unfold Valid; decide +kernel) (by decide) (by decide) (by decide)
  · exact alternating_of_shift (D:=1673196525) (p:=7) (c:=4)
      (by unfold Valid; decide +kernel) (by decide) (by decide) (by decide)
  · exact alternating_of_shift (D:=96845140757687397075) (p:=13) (c:=10)
      (by unfold Valid; decide +kernel) (by decide) (by decide) (by decide)

end TaylorGalois.Reciprocal.Half
