import TaylorGalois.EdgeClassOrder
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Congruence rules and the Frobenius calculation

We work directly with an integer-valued order in characteristic zero.
The reduction field may have arbitrary degree over its prime field.
-/

open Finset
namespace TaylorGalois.Reciprocal.DiscreteOrder

variable {K : Type*} [Field K] {v : DiscreteOrder K} {a b c : K}

theorem Red.trans (ha : v.Red a b) (hb : v.Red b c) : v.Red a c := by
  unfold Red at *
  simpa only [sub_add_sub_cancel] using ha.add hb

theorem Red.symm (ha : v.Red a b) : v.Red b a := by
  intro h
  rw [← neg_sub, v.neg]
  exact ha (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h)))

theorem Red.neg (ha : v.Red a b) : v.Red (-a) (-b) := by
  unfold Red
  rw [neg_sub_neg]
  exact ha.symm

theorem Red.pow (ha : v.Red a b) (hb : b ≠ 0) (hv : v.val b = 0) (j : ℕ) :
    v.Red (a^j) (b^j) := by
  induction j with
  | zero => simp only [pow_zero]; exact .refl _ _
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul ha (fun _ => by rw [v.pow_eq hb,hv,mul_zero]) (fun _ => hv.ge)

theorem Red.pow_one (h : v.Red a 1) (j : ℕ) : v.Red (a^j) 1 := by
  simpa using h.pow one_ne_zero v.one j

theorem Red.val_one (hb : v.Red b 1) : b ≠ 0 ∧ v.val b = 0 := by
  by_cases h : b = 1
  · rw [h]; exact ⟨one_ne_zero,v.one⟩
  have h' := hb (sub_ne_zero.mpr h)
  have h₀ : b ≠ 0 := by
    rintro rfl
    rw [zero_sub,v.neg,v.one] at h'
    exact lt_irrefl _ h'
  have hu := v.add (show b-1 + 1 ≠ 0 from by rwa [sub_add_cancel])
  rw [sub_add_cancel,v.one] at hu
  have hs : -(b-1) + b = 1 := by ring
  have hl := v.add (hs.trans_ne one_ne_zero)
  rw [v.neg,hs,v.one] at hl
  exact ⟨h₀,by omega⟩

theorem Red.div_one (ha : v.Red a 1) (hb : v.Red b 1) : v.Red (a/b) 1 := by
  obtain ⟨h₀,hv⟩ := hb.val_one
  have hs := ha.trans hb.symm
  intro h
  have hm := v.mul h h₀
  rw [sub_mul,div_mul_cancel₀ _ h₀,one_mul,hv,add_zero] at hm
  rw [← hm]
  exact hs (by simpa only [sub_mul,div_mul_cancel₀ _ h₀,one_mul] using mul_ne_zero h h₀)

theorem red_div_of_order (hb : b ≠ 0)
    (h : v.val b < v.val a) : v.Red ((a+b)/b) 1 := by
  intro h'
  have he := v.mul h' hb
  rw [sub_mul,div_mul_cancel₀ _ hb,one_mul,add_sub_cancel_right] at he
  omega

/-- Direct binomial proof of the characteristic-p identity for integral elements. -/
theorem red_add_pow {p : ℕ} (hp : p.Prime) (hv : 0 < v.val (p:K))
    (ha : a ≠ 0) (hb : b ≠ 0) (hva : v.val a = 0) (hvb : v.val b = 0) :
    v.Red ((a+b)^p) (a^p+b^p) := by
  let u := fun i => a^i * b^(p-i) * (p.choose i:K)
  have hsum : (a+b)^p = b^p + ∑ i ∈ (range p).erase 0, u i + a^p := by
    rw [add_pow,sum_range_succ, ← add_sum_erase _ _ (mem_range.mpr hp.pos)]
    simp [u]
  unfold Red
  rw [hsum,show b^p + ∑ i ∈ (range p).erase 0, u i + a^p - (a^p + b^p) =
    ∑ i ∈ (range p).erase 0, u i by ring]
  intro h
  have hl : (1:ℤ) ≤ v.val (∑ i ∈ (range p).erase 0, u i) := by
    refine v.sum_lower ?_ h
    intro i hi hne
    obtain ⟨h₀,hi'⟩ := mem_erase.mp hi
    obtain ⟨d,hd⟩ := hp.dvd_choose_self h₀ (mem_range.mp hi')
    unfold u at hne ⊢
    rw [hd,Nat.cast_mul] at hne ⊢
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp h₂
    rw [v.mul h₁ h₂, v.mul h₃ h₄,v.mul (pow_ne_zero i ha) (pow_ne_zero _ hb),
        v.pow_eq ha,v.pow_eq hb,hva,hvb,mul_zero,mul_zero]
    have := v.nat_integral _ h₄
    omega
  omega

/-- The unique p-th root of a power of two is already in the prime field. -/
theorem red_root_neg_two_pow {p k : ℕ} (hp : p.Prime) (hv : 0 < v.val (p:K))
    (ht : (2:K) ≠ 0) (h₂ : v.val 2 = 0) (ha : a ≠ 0) (hva : v.val a = 0)
    (hr : v.Red (a^p) (-(2:K)^k)) : v.Red a (-(2:K)^k) := by
  have hF : v.Red ((2:K)^p) 2 := by
    simpa only [one_pow,one_add_one_eq_two] using
      red_add_pow hp hv one_ne_zero one_ne_zero v.one v.one
  have hFk := hF.pow ht h₂ k
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hFk
  have hs := red_add_pow hp hv ha (pow_ne_zero k ht) hva
    (by rw [v.pow_eq ht,h₂,mul_zero])
  have he : v.Red (a^p + ((2:K)^k)^p) 0 := by
    unfold Red at *
    simpa only [sub_zero] using
      (show v.Small (a^p + ((2:K)^k)^p) by
        rw [show a^p+((2:K)^k)^p = a^p - -(2:K)^k + (((2:K)^k)^p-2^k) by ring]
        exact hr.add hFk)
  unfold Red
  rw [sub_neg_eq_add]
  intro h
  have hu := hs.trans he
  unfold Red at hu
  rw [sub_zero] at hu
  have hl := hu (pow_ne_zero p h)
  rw [v.pow_eq h] at hl
  exact pos_of_mul_pos_right hl (Int.natCast_nonneg _)

end TaylorGalois.Reciprocal.DiscreteOrder
