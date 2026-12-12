import TaylorGalois.Binomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Transfer of irreducibility to binomial sections

This module identifies the affine changes of variables and the rational
multipliers needed to apply the reciprocal-row results in Section 4.
-/

noncomputable section
namespace TaylorGalois.Binomial

open Polynomial Finset

variable {K : Type*} [Field K] {s t : K}

/-- A change of variables with a polynomial inverse preserves irreducibility. -/
theorem irreducible_comp_iff (f p q : K[X]) (hp : p.comp q = X) (hq : q.comp p = X) :
    Irreducible (f.comp p) ↔ Irreducible f :=
  MulEquiv.irreducible_iff (x := f) (algEquivOfCompEqX p q hp hq)

theorem irreducible_scaled_iff (s : K) (ht : t ≠ 0) (n : ℕ) :
    Irreducible (scaled s t n) ↔ Irreducible (B s n) := by
  refine irreducible_comp_iff _ _ (C t⁻¹ * X) ?_ ?_ <;>
    simp [← mul_assoc, ← map_mul, ht]

/-- The signed binomial multipliers. -/
def multiplier (n j : ℕ) : ℚ := (-1)^j * (n.choose j : ℚ)

theorem multiplier_ne_zero {n j : ℕ} (hj : j ≤ n) : multiplier n j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne')

theorem multiplier_unit {n p j : ℕ} (hp : p.Prime) (hpn : n < p) (hj : j ≤ n) :
    padicValRat p (multiplier n j) = 0 := by
  have hnd : ¬ p ∣ n.choose j := by
    intro h
    have hpf : p ∣ n.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hj]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact hpn.not_ge (hp.dvd_factorial.mp hpf)
  rcases neg_one_pow_eq_or ℚ j with he | he <;>
    simp [multiplier, he, padicValNat.eq_zero_of_not_dvd hnd]

variable [CharZero K]

theorem gamma_ne_zero (hs : Admissible s) (n : ℕ) : b (s+1) n ≠ 0 := by
  intro h
  exact mul_ne_zero (hs n) (b_ne_zero hs n) (by rw [← b_shift, h, mul_zero])

theorem irreducible_B_iff (hs : Admissible s) (n : ℕ) :
    Irreducible (B s n) ↔ Irreducible (T s n) := by
  have h : (1 - X : K[X]).comp (1 - X) = X := by simp
  rw [← irreducible_comp_iff (B s n) _ _ h h, affine_B hs n,
    irreducible_isUnit_mul (isUnit_C.mpr (gamma_ne_zero hs n).isUnit)]

/-- Identification with reciprocal rows in the exact normalization of Section 4. -/
theorem T_eq_row (s : K) (n : ℕ) :
    T s n = ∑ j ∈ range (n+1), monomial j ((multiplier n j : K) * s / (s + j)) := by
  unfold T
  apply Finset.sum_congr rfl
  intro j _
  rw [C_mul_X_pow_eq_monomial]
  simp [multiplier]

theorem T_half (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    T (1/2 : K) n =
      ∑ j ∈ range (n+1), monomial j ((multiplier n j : K) / (2 * (j : K) + 1)) := by
  rw [T_eq_row]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hden : (1/2 : K) + j = (2 * (j : K) + 1) / 2 := by ring
  rw [hden, ← mul_div_assoc, mul_one, div_div_div_cancel_right₀ (two_ne_zero : (2 : K) ≠ 0)]

theorem irreducible_central_iff (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Irreducible (central K n) ↔ Irreducible
      (∑ j ∈ range (n+1), monomial j ((multiplier n j : K) / (2 * (j : K) + 1))) := by
  rw [central_eq_scaled, irreducible_scaled_iff _ (by norm_num),
    irreducible_B_iff (admissible_half K), T_half]

end TaylorGalois.Binomial

end

/-!
# Galois transfer for affine changes of variable

In a common normal extension, corresponding roots are related by polynomial
evaluation over the base field. The induced bijection conjugates the entire
Galois image. In particular both alternating containment and full symmetry
pass from the reciprocal rows to the original Taylor sections.
-/

noncomputable section
namespace TaylorGalois.Binomial

open Polynomial Equiv.Perm

variable {K : Type*} [Field K]

/-- A polynomial coordinate change, with polynomial inverse, gives a bijection of roots. -/
def rootsChange (E : Type*) [Field E] [Algebra K E]
    {p q f g : K[X]} {c : K} (hp : p ≠ 0) (hq : q ≠ 0) (hc : c ≠ 0)
    (hfg : f.comp g = X) (hgf : g.comp f = X) (h : p.comp f = C c * q) :
    q.rootSet E ≃ p.rootSet E where
  toFun x := ⟨aeval x.val f, by
    rw [mem_rootSet_of_ne hp, ← aeval_comp, h, map_mul, (mem_rootSet_of_ne hq).mp x.property,
      mul_zero]⟩
  invFun y := ⟨aeval y.val g, by
    rw [mem_rootSet_of_ne hq]
    have hz := congrArg (aeval (aeval y.val g)) h
    rw [← aeval_comp, comp_assoc, hfg, comp_X, (mem_rootSet_of_ne hp).mp y.property,
      map_mul, aeval_C] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left ((map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hc)⟩
  left_inv x := by
    apply Subtype.ext
    change aeval (aeval x.val f) g = x.val
    rw [← aeval_comp, hgf, aeval_X]
  right_inv y := by
    apply Subtype.ext
    change aeval (aeval y.val g) f = y.val
    rw [← aeval_comp, hfg, aeval_X]

/-- Conjugacy of the Galois actions after an invertible coordinate change. -/
theorem gal_change_mem_iff (E : Type*) [Field E] [Algebra K E] [Normal K E]
    {p q f g : K[X]} {c : K} [Fact ((p.map (algebraMap K E)).Splits)]
    [Fact ((q.map (algebraMap K E)).Splits)] (hp : p ≠ 0) (hq : q ≠ 0) (hc : c ≠ 0)
    (hfg : f.comp g = X) (hgf : g.comp f = X) (h : p.comp f = C c * q)
    (τ : Equiv.Perm (q.rootSet E)) :
    τ ∈ (Gal.galActionHom q E).range ↔
    (rootsChange E hp hq hc hfg hgf h).permCongr τ ∈ (Gal.galActionHom p E).range := by
  let e := rootsChange E hp hq hc hfg hgf h
  have he (γ : E ≃ₐ[K] E) :
      e.permCongr (Gal.galActionHom q E (Gal.restrict q E γ)) =
        Gal.galActionHom p E (Gal.restrict p E γ) := by
    apply Equiv.ext
    intro y
    apply Subtype.ext
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Equiv.permCongr_apply, e.symm_apply_apply, Gal.galActionHom_restrict]
    change aeval (Gal.galActionHom q E (Gal.restrict q E γ) x).val f = γ (aeval x.val f)
    rw [Gal.galActionHom_restrict, aeval_algHom_apply]
  constructor
  · rintro ⟨σ, rfl⟩
    obtain ⟨γ, rfl⟩ := Gal.restrict_surjective q E σ
    exact ⟨_, (he γ).symm⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨γ, rfl⟩ := Gal.restrict_surjective p E σ
    exact ⟨_, e.permCongr.injective ((he γ).trans hσ)⟩

private theorem conjugate_subgroups {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {H : Subgroup (Equiv.Perm α)}
    {G : Subgroup (Equiv.Perm β)} (e : α ≃ β)
    (he : ∀ τ, τ ∈ H ↔ e.permCongr τ ∈ G) :
    (alternatingGroup α ≤ H ↔ alternatingGroup β ≤ G) ∧ (H = ⊤ ↔ G = ⊤) := by
  have hsign (τ : Equiv.Perm α) :
      e.permCongr τ ∈ alternatingGroup β ↔ τ ∈ alternatingGroup α := by
    rw [mem_alternatingGroup, mem_alternatingGroup, sign_permCongr]
  constructor
  · constructor
    · intro hh τ ht
      obtain ⟨σ, rfl⟩ := e.permCongr.surjective τ
      exact (he σ).mp (hh ((hsign σ).mp ht))
    · exact fun hg τ ht => (he τ).mpr (hg ((hsign τ).mpr ht))
  · constructor
    · intro hh
      apply top_unique
      intro τ _
      obtain ⟨σ, rfl⟩ := e.permCongr.surjective τ
      exact (he σ).mp (by rw [hh]; trivial)
    · intro hg
      apply top_unique
      intro τ _
      exact (he τ).mpr (by rw [hg]; trivial)

variable [CharZero K] {s t : K}

/-- `T` and the corresponding binomial section have conjugate Galois images
in every common normal extension over which they split. -/
theorem gal_T_transfer (E : Type*) [Field E] [Algebra K E] [Normal K E]
    (hs : Admissible s) (ht : t ≠ 0) (n : ℕ)
    [Fact (((T s n).map (algebraMap K E)).Splits)]
    [Fact (((scaled s t n).map (algebraMap K E)).Splits)]
    [DecidableEq ((T s n).rootSet E)] [DecidableEq ((scaled s t n).rootSet E)] :
    (alternatingGroup ((T s n).rootSet E) ≤ (Gal.galActionHom (T s n) E).range ↔
      alternatingGroup ((scaled s t n).rootSet E) ≤ (Gal.galActionHom (scaled s t n) E).range) ∧
    ((Gal.galActionHom (T s n) E).range = ⊤ ↔
      (Gal.galActionHom (scaled s t n) E).range = ⊤) := by
  let f : K[X] := C t⁻¹ * (1 - X)
  let g : K[X] := 1 - C t * X
  have hfg : f.comp g = X := by simp [f, g, ← mul_assoc, ← map_mul, ht]
  have hgf : g.comp f = X := by simp [f, g, ← mul_assoc, ← map_mul, ht]
  have hp : scaled s t n ≠ 0 := by
    intro h
    have := eval_zero_scaled s t n
    simp [h] at this
  have hq : T s n ≠ 0 := by
    intro h
    have := coeff_T s n 0
    simp [h, show s ≠ 0 by simpa using hs 0] at this
  have h : (scaled s t n).comp f = C (b (s+1) n) * T s n := by
    rw [scaled, comp_assoc, mul_comp, C_comp, X_comp, ← affine_B hs]
    simp [f, ← mul_assoc, ← map_mul, ht]
  exact conjugate_subgroups (rootsChange E hp hq (gamma_ne_zero hs n) hfg hgf h)
    (gal_change_mem_iff E hp hq (gamma_ne_zero hs n) hfg hgf h)

/-- The same transfer, written with any chosen polynomial representatives.
This avoids transporting typeclass instances when a reciprocal row or its
binomial section has already been normalized. -/
theorem gal_transfer_of_eq (E : Type*) [Field E] [Algebra K E] [Normal K E]
    (hs : Admissible s) (ht : t ≠ 0) (n : ℕ) {p q : K[X]}
    (hp : p = scaled s t n) (hq : q = T s n)
    [Fact ((q.map (algebraMap K E)).Splits)] [Fact ((p.map (algebraMap K E)).Splits)]
    [DecidableEq (q.rootSet E)] [DecidableEq (p.rootSet E)] :
    (alternatingGroup (q.rootSet E) ≤ (Gal.galActionHom q E).range ↔
      alternatingGroup (p.rootSet E) ≤ (Gal.galActionHom p E).range) ∧
    ((Gal.galActionHom q E).range = ⊤ ↔ (Gal.galActionHom p E).range = ⊤) := by
  subst p q
  exact gal_T_transfer E hs ht n

theorem gal_B_transfer (E : Type*) [Field E] [Algebra K E] [Normal K E]
    (hs : Admissible s) (n : ℕ)
    [Fact (((T s n).map (algebraMap K E)).Splits)]
    [Fact (((B s n).map (algebraMap K E)).Splits)]
    [DecidableEq ((T s n).rootSet E)] [DecidableEq ((B s n).rootSet E)] :
    (alternatingGroup ((T s n).rootSet E) ≤ (Gal.galActionHom (T s n) E).range ↔
      alternatingGroup ((B s n).rootSet E) ≤ (Gal.galActionHom (B s n) E).range) ∧
    ((Gal.galActionHom (T s n) E).range = ⊤ ↔ (Gal.galActionHom (B s n) E).range = ⊤) :=
  gal_transfer_of_eq E hs one_ne_zero n (scaled_one s n).symm rfl

theorem gal_central_transfer (K E : Type*) [Field K] [CharZero K]
    [Field E] [Algebra K E] [Normal K E] (n : ℕ)
    [Fact (((T (1/2 : K) n).map (algebraMap K E)).Splits)]
    [Fact (((central K n).map (algebraMap K E)).Splits)]
    [DecidableEq ((T (1/2 : K) n).rootSet E)] [DecidableEq ((central K n).rootSet E)] :
    (alternatingGroup ((T (1/2 : K) n).rootSet E) ≤ (Gal.galActionHom (T (1/2 : K) n) E).range ↔
      alternatingGroup ((central K n).rootSet E) ≤ (Gal.galActionHom (central K n) E).range) ∧
    ((Gal.galActionHom (T (1/2 : K) n) E).range = ⊤ ↔
      (Gal.galActionHom (central K n) E).range = ⊤) :=
  gal_transfer_of_eq E (admissible_half K) (show (4 : K) ≠ 0 by norm_num) n
    (central_eq_scaled K n) rfl

end TaylorGalois.Binomial
