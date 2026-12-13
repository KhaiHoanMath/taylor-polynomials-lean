import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.NormNum

/-!
# A first Newton edge with coprime height and length

The proof uses the multiplicative Gauss norm of a polynomial. Raising
the p-adic absolute value to the horizontal length of the edge avoids
fractional exponents. This gives a factor-degree test without constructing
a splitting field or choosing a prime above p.
-/

noncomputable section
namespace TaylorGalois.Tail.Edge
open Polynomial Finset

variable {p m : ℕ} [Fact p.Prime]

private def v (p m : ℕ) (x : ℤ) : ℝ := (padicNorm p x : ℝ)^m

private theorem nn (p m : ℕ) (x : ℤ) : 0 ≤ v p m x :=
  pow_nonneg (by exact_mod_cast padicNorm.nonneg (p := p) (x:ℚ)) _

private theorem upper (m : ℕ) (x : ℤ) : v p m x ≤ 1 :=
  pow_le_one₀ (by exact_mod_cast padicNorm.nonneg (p := p) (x:ℚ))
    (by exact_mod_cast padicNorm.of_int (p := p) x)

private theorem mul (m : ℕ) (x y : ℤ) : v p m (x*y) = v p m x * v p m y := by
  unfold v
  rw [Int.cast_mul,padicNorm.mul,Rat.cast_mul,mul_pow]

private theorem nonarch (m : ℕ) : IsNonarchimedean (v p m) := by
  intro x y
  have h : padicNorm p ((x:ℚ)+y) ≤ max (padicNorm p x) (padicNorm p y) :=
    padicNorm.nonarchimedean
  unfold v
  rw [Int.cast_add]
  rcases le_max_iff.mp h with h|h
  · exact le_max_of_le_left (pow_le_pow_left₀
      (by exact_mod_cast padicNorm.nonneg (p := p) ((x:ℚ)+y)) (by exact_mod_cast h) _)
  · exact le_max_of_le_right (pow_le_pow_left₀
      (by exact_mod_cast padicNorm.nonneg (p := p) ((x:ℚ)+y)) (by exact_mod_cast h) _)

private def av (p : ℕ) [Fact p.Prime] (hm : 0 < m) : AbsoluteValue ℤ ℝ where
  toFun := v p m
  map_mul' := mul m
  nonneg' := nn p m
  eq_zero' x := by
    unfold v
    constructor
    · intro h
      have hp : padicNorm p (x:ℚ) = 0 := by exact_mod_cast eq_zero_of_pow_eq_zero h
      exact_mod_cast padicNorm.zero_of_padicNorm_eq_zero hp
    · rintro rfl
      simp [padicNorm.zero,zero_pow hm.ne']
  add_le' x y := le_trans (nonarch m x y)
    (max_le (le_add_of_nonneg_right (nn _ _ _)) (le_add_of_nonneg_left (nn _ _ _)))

omit [Fact p.Prime] in
private theorem formula (m : ℕ) {x : ℤ} (hx : x ≠ 0) :
    v p m x = ((p:ℝ)⁻¹)^(m * padicValInt p x) := by
  unfold v
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hx : (x:ℚ) ≠ 0),
    padicValRat.of_int,zpow_neg,zpow_natCast,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast,
    mul_comm,pow_mul]
  simp only [inv_pow]

private theorem unit (m : ℕ) {x : ℤ} (hx : ¬(p:ℤ) ∣ x) : v p m x = 1 := by
  rw [v,(padicNorm.int_eq_one_iff _).mpr hx,Rat.cast_one,one_pow]


private theorem gn_const (hm : 0 < m) {c : ℝ} (hc : 0 < c) (h1 : c ≤ 1)
    {P : ℤ[X]} (h0 : v p m (P.coeff 0) = c^m)
    (hl : ∀ i < m, P.coeff 0 ∣ P.coeff i) :
    P.gaussNorm (av p hm) c = c^m := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := P.exists_eq_gaussNorm (av p hm) c
    rw [hi]
    change v p m (P.coeff i) * c^i ≤ _
    rcases lt_or_ge i m with h|h
    · obtain ⟨z,hz⟩ := hl i h
      rw [hz,mul,h0,mul_assoc]
      exact mul_le_of_le_one_right (by positivity)
        ((mul_le_of_le_one_right (nn _ _ _) (pow_le_one₀ hc.le h1)).trans (upper m _))
    · exact (mul_le_of_le_one_left (by positivity) (upper m _)).trans
        (pow_le_pow_of_le_one hc.le h1 h)
  · rw [← h0,← mul_one (v p m _),← pow_zero c]
    exact P.le_gaussNorm (av p hm) hc.le 0

private theorem gn_factor (hm : 0 < m) {c : ℝ} (hc : 0 < c) {f g : ℤ[X]}
    (h0 : v p m ((f*g).coeff 0) = c^m)
    (h : (f*g).gaussNorm (av p hm) c = c^m) :
    f.gaussNorm (av p hm) c = v p m (f.coeff 0) := by
  rw [mul_coeff_zero,mul] at h0
  rw [gaussNorm_mul (v := av p hm) (nonarch m) hc,← h0] at h
  have lo (q : ℤ[X]) : v p m (q.coeff 0) ≤ q.gaussNorm (av p hm) c := by
    have hx := q.le_gaussNorm (av p hm) hc.le 0
    rw [pow_zero,mul_one] at hx
    exact hx
  have hg : 0 < v p m (g.coeff 0) :=
    pos_of_mul_pos_right (h0.symm ▸ pow_pos hc m) (nn _ _ _)
  refine le_antisymm ?_ (lo f)
  apply le_of_mul_le_mul_right _ hg
  exact (mul_le_mul_of_nonneg_left (lo g) (f.gaussNorm_nonneg _ hc.le)).trans_eq h

omit [Fact p.Prime] in
private theorem pair {f g : ℤ[X]} (hp : ¬(p:ℤ) ∣ (f*g).coeff m) :
    ∃ i j : ℕ, i+j = m ∧ ¬(p:ℤ) ∣ f.coeff i ∧ ¬(p:ℤ) ∣ g.coeff j := by
  by_contra! h
  apply hp
  rw [coeff_mul]
  apply dvd_sum
  rintro ⟨i,j⟩ hij
  by_cases hi : (p:ℤ) ∣ f.coeff i
  · exact dvd_mul_of_dvd_left hi _
  · exact dvd_mul_of_dvd_right (h i j (mem_antidiagonal.mp hij) hi) _


/-- If the first edge has coprime height and length, a factor whose
constant coefficient is divisible by p has degree at least m and
accounts for the full p-primary part of the constant coefficient. -/
theorem factor {f g : ℤ[X]} (hm : 0 < m)
    (hz : (f*g).coeff 0 ≠ 0)
    (hl : ∀ i < m, (f*g).coeff 0 ∣ (f*g).coeff i)
    (hs : ¬(p:ℤ) ∣ (f*g).coeff m)
    (hc : m.Coprime (padicValInt p ((f*g).coeff 0)))
    (hf : (p:ℤ) ∣ f.coeff 0) :
    m ≤ f.natDegree ∧ ¬(p:ℤ) ∣ g.coeff 0 := by
  let e := padicValInt p ((f*g).coeff 0)
  let c := ((p:ℝ)⁻¹)^e
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp₀ : 0 < (p:ℝ)⁻¹ := by positivity
  have hp₁ : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hpos : 0 < c := pow_pos hp₀ _
  have h0 : v p m ((f*g).coeff 0) = c^m := by
    rw [formula m hz,mul_comm,pow_mul]
  have h := gn_const hm hpos (pow_le_one₀ hp₀.le hp₁.le) h0 hl
  obtain ⟨i,j,hij,hi,hj⟩ := pair hs
  have bound {u w : ℤ[X]} {k : ℕ} (he : u*w = f*g) (hu : ¬(p:ℤ) ∣ u.coeff k) :
      c^k ≤ v p m (u.coeff 0) := by
    have hx := u.le_gaussNorm (av p hm) hpos.le k
    change v p m (u.coeff k) * c^k ≤ _ at hx
    rw [unit m hu,one_mul,gn_factor hm hpos (he.symm ▸ h0) (he.symm ▸ h)] at hx
    exact hx
  have hi' := bound rfl hi
  have hj' := bound (mul_comm g f) hj
  rw [mul_coeff_zero,mul] at h0
  have hei : c^i = v p m (f.coeff 0) := by
    refine le_antisymm hi' ?_
    apply le_of_mul_le_mul_right _ (pow_pos hpos j)
    refine (mul_le_mul_of_nonneg_left hj' (nn p m _)).trans_eq ?_
    rw [h0,← pow_add,hij]
  rw [mul_coeff_zero] at hz
  rw [formula m (left_ne_zero_of_mul hz)] at hei
  unfold c at hei
  rw [← pow_mul] at hei
  have hval : e*i = m*padicValInt p (f.coeff 0) :=
    (pow_right_strictAnti₀ hp₀ hp₁).injective hei
  have hmi : m ∣ i := hc.dvd_of_dvd_mul_left ⟨_,hval⟩
  have hi₀ : 0 < i := Nat.pos_of_ne_zero (fun he => hi (he.symm ▸ hf))
  have hle := Nat.le_of_dvd hi₀ hmi
  have hfj : j = 0 := by omega
  rw [hfj] at hj
  exact ⟨hle.trans (le_natDegree_of_ne_zero (fun h => hi (by rw [h];exact dvd_zero _))),hj⟩

end TaylorGalois.Tail.Edge
