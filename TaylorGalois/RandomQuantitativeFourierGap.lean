import TaylorGalois.RandomFourierGap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# A modulus-uniform Fourier gap for positive interval laws

Orthogonality and a telescoping sum bound the distance from a nontrivial
cyclic character to one by 1/P. The parallelogram law then gives a spectral
gap c/P² from the positive masses at the first two consecutive letters.
This is a finite algebraic argument, with no analytic concentration theorem
assumed.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped Classical BigOperators

private theorem norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖=1) (j : ℕ) :
    ‖z^j-1‖≤(j:ℝ)*‖z-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
      have he : z^(j+1)-1=z^j*(z-1)+(z^j-1) := by rw [pow_succ]; ring
      rw [he]
      calc
        _ ≤ ‖z^j*(z-1)‖+‖z^j-1‖ := norm_add_le _ _
        _ ≤ ‖z-1‖+(j:ℝ)*‖z-1‖ := by
          rw [norm_mul,norm_pow,hz,one_pow,one_mul]
          exact add_le_add le_rfl ih
        _ = _ := by push_cast; ring

/-- Orthogonality gives an elementary quantitative separation for cyclic
characters; it is uniform in the modulus. -/
theorem character_step_norm_lower {P : ℕ} [NeZero P]
    {ψ : AddChar (ZMod P) ℂ} (hψ : ψ≠0) :
    (1:ℝ)/(P:ℝ)≤‖1-ψ 1‖ := by
  have hP : (0:ℝ)<P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hs : ∑ x : ZMod P, ψ x=0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  have hbound (x : ZMod P) : ‖1-ψ x‖≤(P:ℝ)*‖1-ψ 1‖ := by
    have he : ψ x=(ψ 1)^x.val := by
      simpa only [nsmul_one,ZMod.natCast_zmod_val] using ψ.map_nsmul_eq_pow x.val 1
    calc
      _ = ‖(ψ 1)^x.val-1‖ := by rw [he,norm_sub_rev]
      _ ≤ (x.val:ℝ)*‖ψ 1-1‖ := norm_pow_sub_one_le (ψ.norm_apply 1) x.val
      _ ≤ (P:ℝ)*‖1-ψ 1‖ := by
        rw [norm_sub_rev (ψ 1) 1]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (ZMod.val_lt x).le) (norm_nonneg _)
  have hsum : (P:ℝ)≤(P:ℝ)*((P:ℝ)*‖1-ψ 1‖) := by
    calc
      (P:ℝ)=‖∑ x : ZMod P, (1-ψ x)‖ := by
        rw [sum_sub_distrib,hs,sub_zero]
        simp [ZMod.card]
      _ ≤ ∑ x : ZMod P, ‖1-ψ x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod P, (P:ℝ)*‖1-ψ 1‖ := sum_le_sum fun x _ => hbound x
      _ = _ := by simp [ZMod.card]
  apply (div_le_iff₀ hP).mpr
  have hh : (P:ℝ)*1≤(P:ℝ)*((P:ℝ)*‖1-ψ 1‖) := by simpa using hsum
  have hstep : 1≤(P:ℝ)*‖1-ψ 1‖ := (mul_le_mul_iff_right₀ hP).mp hh
  simpa only [mul_comm] using hstep

/-- Quantitative strict convexity obtained by reserving equal masses at two
unit vectors. -/
theorem norm_weighted_sum_defect {α : Type*} [Fintype α]
    {p : α → ℝ} (hp : ∀ a,0≤p a) (hs : ∑ a,p a=1)
    (z : α → ℂ) (hz : ∀ a,‖z a‖=1) {i j : α} (hij : i≠j)
    {c : ℝ} (hc : 0≤c) (hci : c≤p i) (hcj : c≤p j) :
    ‖∑ a,(p a:ℂ)*z a‖≤1-c/4*‖z i-z j‖^2 := by
  classical
  let q : α → ℝ := fun a => p a-(if a=i then c else 0)-(if a=j then c else 0)
  have hq (a : α) : 0≤q a := by
    by_cases hi : a=i
    · subst a
      simp only [q,if_neg hij,sub_zero]
      exact sub_nonneg.mpr hci
    · by_cases hj : a=j
      · subst a
        simp only [q,if_neg hij.symm,sub_zero]
        exact sub_nonneg.mpr hcj
      · simpa [q,hi,hj] using hp a
  have hqs : ∑ a,q a=1-2*c := by
    simp only [q,sum_sub_distrib]
    simp [hs]
    ring
  have he : (∑ a,(p a:ℂ)*z a)=(c:ℂ)*(z i+z j)+∑ a,(q a:ℂ)*z a := by
    calc
      _ = ∑ a, ((q a:ℂ)*z a+(if a=i then (c:ℂ)*z i else 0)+
          (if a=j then (c:ℂ)*z j else 0)) := by
        apply sum_congr rfl
        intro a _
        by_cases hi : a=i <;> by_cases hj : a=j <;>
          simp [q,hi,hj,hij,hij.symm] <;> ring
      _ = _ := by rw [sum_add_distrib,sum_add_distrib]; simp; ring
  have hrest : ‖∑ a,(q a:ℂ)*z a‖≤∑ a,q a := by
    apply (norm_sum_le _ _).trans
    apply le_of_eq
    apply sum_congr rfl
    intro a _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hq a),hz a,mul_one]
  have hquad := parallelogram_law_with_norm ℝ (z i) (z j)
  rw [hz i,hz j] at hquad
  have hpair : ‖z i+z j‖≤2-‖z i-z j‖^2/4 := by
    nlinarith [sq_nonneg (‖z i+z j‖-2)]
  rw [he]
  calc
    _ ≤ ‖(c:ℂ)*(z i+z j)‖+‖∑ a,(q a:ℂ)*z a‖ := norm_add_le _ _
    _ ≤ c*‖z i+z j‖+(1-2*c) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
      exact add_le_add le_rfl (hrest.trans_eq hqs)
    _ ≤ c*(2-‖z i-z j‖^2/4)+(1-2*c) :=
      add_le_add (mul_le_mul_of_nonneg_left hpair hc) le_rfl
    _ = _ := by ring

/-- A single positive law supplies a c/P² gap for every modulus P. -/
theorem positive_law_quantitative_fourier_gap {L : ℕ} (hL : 2≤L)
    {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) :
    ∃ c : ℝ, 0<c ∧ c≤1/4 ∧ ∀ (P : ℕ), ∀ [NeZero P],
      ∀ ψ : AddChar (ZMod P) ℂ, ψ≠0 →
      ‖coefficientTransform p (residueLetter (P := P)) ψ‖≤1-c/(P:ℝ)^2 := by
  let i : Fin L := ⟨0,by omega⟩
  let j : Fin L := ⟨1,by omega⟩
  let c := min (p i) (p j)
  have hc : 0<c := lt_min (hp i) (hp j)
  have hci : c≤p i := min_le_left _ _
  have hcj : c≤p j := min_le_right _ _
  have hc1 : c≤1 := hci.trans (by
    rw [← hs]
    exact single_le_sum (fun a _ => (hp a).le) (mem_univ i))
  refine ⟨c/4,by positivity,by linarith,?_⟩
  intro P _ ψ hψ
  have hP : (0:ℝ)<P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hstep := character_step_norm_lower hψ
  have hdist : ‖ψ (residueLetter i)-ψ (residueLetter j)‖=‖1-ψ 1‖ := by
    have htwo : ψ (2:ZMod P)=ψ 1*ψ 1 := by
      simpa only [one_add_one_eq_two] using ψ.map_add_eq_mul 1 1
    simp only [residueLetter,i,j,Nat.zero_add,Nat.cast_one]
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat]
    rw [htwo,show ψ 1-ψ 1*ψ 1=ψ 1*(1-ψ 1) by ring]
    rw [norm_mul,ψ.norm_apply,one_mul]
  have hh := norm_weighted_sum_defect (fun a => (hp a).le) hs
    (fun a => ψ (residueLetter a)) (fun a => ψ.norm_apply _) (i := i) (j := j)
    (by intro h; have := congrArg Fin.val h; simp [i,j] at this) hc.le hci hcj
  rw [hdist] at hh
  apply hh.trans
  have hsq : (1/(P:ℝ))^2≤‖1-ψ 1‖^2 :=
    pow_le_pow_left₀ (by positivity) hstep 2
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0≤c/4)
  have he : c/4*(1/(P:ℝ))^2=(c/4)/(P:ℝ)^2 := by ring
  rw [he] at hmul
  linarith

end TaylorGalois.RandomPolynomial
