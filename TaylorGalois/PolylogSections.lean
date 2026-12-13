import TaylorGalois.PolylogEdge
import TaylorGalois.PolylogPrimes
import TaylorGalois.CountFieldPlaces
import TaylorGalois.NewtonOrder

/-!
# Irreducibility of polylogarithm sections

These arguments are uniform in the weight k as soon as k² ≤ n,
2k ≤ n, and in the nonzero rational constant term as soon as the
numerator and denominator have absolute value at most n/2.
-/

open Polynomial Finset Filter
namespace TaylorGalois.Polylog
open Reciprocal

/-- The section of degree n of c + Liₖ(X). -/
noncomputable def L (c : ℚ) (k n : ℕ) : ℚ[X] :=
  ∑ i ∈ range (n+1), monomial i (if i = 0 then c else ((i:ℚ)^k)⁻¹)

variable {c : ℚ} {n p k : ℕ}

theorem L_eq (c : ℚ) (k n : ℕ) :
    L c k n = C c + ∑ j ∈ range n, C ((((j+1:ℕ):ℚ)^k)⁻¹) * X^(j+1) := by
  rw [L, sum_range_succ', add_comm]
  simp only [Nat.succ_ne_zero, ↓reduceIte, C_mul_X_pow_eq_monomial]
  rfl

theorem coeff_L (c : ℚ) (k n i : ℕ) :
    (L c k n).coeff i =
      if i ≤ n then (if i = 0 then c else ((i:ℚ)^k)⁻¹) else 0 := by
  simp [L, finsetSum_coeff, coeff_monomial, mem_range]

theorem coeff_ne (hc : c ≠ 0) {i : ℕ} (hi : i ≤ n) :
    (L c k n).coeff i ≠ 0 := by
  rw [coeff_L, if_pos hi]
  split
  · exact hc
  · exact inv_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr ‹i ≠ 0›))

theorem degree (hc : c ≠ 0) (k n : ℕ) : (L c k n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (coeff_ne hc le_rfl)
  exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by rw [coeff_L, if_neg hi.not_ge])

/-- Sufficient numerical bounds for this proof. -/
structure Ready (c : ℚ) (k n : ℕ) : Prop where
  large : 2^82 ≤ n
  square : k^2 ≤ n
  weight : 2*k ≤ n
  numerator : 2*c.num.natAbs ≤ n
  denominator : 2*c.den ≤ n

theorem eventually_ready (c : ℚ) (k : ℕ) : ∀ᶠ n in atTop, Ready c k n := by
  filter_upwards [eventually_ge_atTop (2^82 : ℕ), eventually_ge_atTop (k^2),
    eventually_ge_atTop (2*k), eventually_ge_atTop (2*c.num.natAbs),
    eventually_ge_atTop (2*c.den)] with n h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem val_constant (hc : c ≠ 0) (hb : Ready c k n) (hp : p ∈ primes n) :
    padicValRat p c = 0 := by
  obtain ⟨hl,_,_⟩ := mem_primes.mp hp
  have h₁ : ¬p ∣ c.num.natAbs :=
    Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc))
      (by have := hb.numerator; omega)
  have h₂ : ¬p ∣ c.den :=
    Nat.not_dvd_of_pos_of_lt c.den_pos (by have := hb.denominator; omega)
  simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd h₁,
    padicValNat.eq_zero_of_not_dvd h₂]

theorem val_coeff (hc : c ≠ 0) (hb : Ready c k n) (hp : p ∈ primes n)
    {i : ℕ} (hi : i ≤ n) :
    padicValRat p ((L c k n).coeff i) = if i = p then -(k:ℤ) else 0 := by
  obtain ⟨hl,_,hprime⟩ := mem_primes.mp hp
  let : Fact p.Prime := ⟨hprime⟩
  rw [coeff_L, if_pos hi]
  by_cases h : i = 0
  · rw [if_pos h, if_neg (by omega : i ≠ p)]
    exact val_constant hc hb hp
  rw [if_neg h, padicValRat.inv, padicValRat.pow]
  by_cases hip : i = p
  · rw [if_pos hip,hip,padicValRat.self hprime.one_lt,mul_one]
  have hnd : ¬p ∣ i := by
    rintro ⟨d,rfl⟩
    have h₂ : 2 ≤ d := by
      by_contra! he
      rcases (show d = 0 ∨ d = 1 by omega) with h | h <;> simp_all
    have := Nat.mul_le_mul_left p h₂
    omega
  rw [if_neg hip,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hnd]
  simp

theorem section_edge (hc : c ≠ 0) (hb : Ready c k n) (hp : p ∈ primes n)
    {K : Type*} [Field K] [CharZero K] (v : DiscreteOrder K)
    (hv : ∀ x : ℚ, x ≠ 0 → v.val x = padicValRat p x) :
    Edge v ((L c k n).map (Rat.castHom K)) p k := by
  obtain ⟨hl,hu,hprime⟩ := mem_primes.mp hp
  have hn := hb.large
  let g := (L c k n).map (Rat.castHom K)
  have ce (i : ℕ) : g.coeff i = ((L c k n).coeff i : K) := coeff_map (Rat.castHom K) i
  have cn {i : ℕ} (hi : i ≤ n) : g.coeff i ≠ 0 := by
    rw [ce]; exact Rat.cast_ne_zero.mpr (coeff_ne hc hi)
  have cv {i : ℕ} (hi : i ≤ n) :
      v.val (g.coeff i) = if i = p then -(k:ℤ) else 0 := by
    rw [ce, hv _ (coeff_ne hc hi), val_coeff hc hb hp hi]
  have hd : g.natDegree = n :=
    (natDegree_map_eq_of_injective (Rat.castHom K).injective _).trans (degree hc _ _)
  change Edge v g p k
  refine ⟨cn (Nat.zero_le _), (cv (Nat.zero_le _)).trans (if_neg hprime.ne_zero.symm),
    ?_,cn (by omega), (cv (by omega : p ≤ n)).trans (if_pos rfl), ?_⟩
  · rw [← coeff_natDegree, hd, cv le_rfl, if_neg (by omega : n ≠ p)]
  intro i hip hi
  rw [cv ((le_natDegree_of_ne_zero hi).trans_eq hd), if_neg hip]

variable (F : Type*) [Field F] [NumberField F]

theorem irreducible (hc : c ≠ 0) (hk : 0 < k) (hb : Ready c k n)
    (hu : UnramifiedAbove F (n/2)) :
    Irreducible ((L c k n).map (Rat.castHom F)) := by
  let f := (L c k n).map (Rat.castHom F)
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective (Rat.castHom F).injective _).trans (degree hc _ _)
  have hn := hb.large
  have none (g h : F[X]) (he : f = g*h) (hg : 0 < g.natDegree)
      (hs : 2*g.natDegree ≤ n) : False := by
    obtain ⟨p,hp,hnd⟩ := avoiding_prime hb.large hk hb.square hg (by omega)
    obtain ⟨hl,hu',hprime⟩ := mem_primes.mp hp
    obtain ⟨v,hv⟩ := exists_order F hprime (hu p hprime (by omega))
    have edge : Edge v f p k := section_edge hc hb hp v hv
    rw [he] at edge
    exact hnd (edge.dvd_small_factor ((congrArg natDegree he.symm).trans hd)
      hprime hk (by have := hb.weight; omega) (by omega) (by omega))
  change Irreducible f
  refine ⟨fun h => ?_,fun g h he => ?_⟩
  · have h₁ := isUnit_iff_degree_eq_zero.mp h
    exact (natDegree_pos_iff_degree_pos.mp (by omega : 0 < f.natDegree)).ne' h₁
  have hnz : f ≠ 0 := fun hz => by simp [hz] at hd; omega
  obtain ⟨hg,hh⟩ := mul_ne_zero_iff.mp (show g*h ≠ 0 from he ▸ hnz)
  rw [he,natDegree_mul hg hh] at hd
  by_cases hg' : g.natDegree = 0
  · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg, hg']; simp))
  by_cases hh' : h.natDegree = 0
  · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hh, hh']; simp))
  exfalso
  by_cases hsmall : 2*g.natDegree ≤ n
  · exact none g h he (by omega) hsmall
  exact none h g (he.trans (mul_comm _ _)) (by omega) (by omega)

end TaylorGalois.Polylog
