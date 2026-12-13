import TaylorGalois.RandomFactorMoments
import TaylorGalois.RandomElementaryFactorial
import TaylorGalois.RandomPrimeHarmonic

/-!
# Sharp binomial-moment upper tails for small factors

The threshold and moment order are separate parameters. Choosing the
moment order below the threshold retains the usual Poisson-scale upper
tail rather than losing a constant factor in the mean.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 400000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

theorem choose_mul_eventMass_count_ge_le_moment {Ω A : Type*} [Fintype Ω] [Fintype A]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (s : Finset A) (E : A → Ω → Prop) (K k : ℕ) :
    (K.choose k : ℝ)*eventMass w (fun x => K ≤ (s.filter (fun b => E b x)).card) ≤
      intersectionMoment w s E k := by
  rw [intersectionMoment_eq_choose,eventMass,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : K ≤ (s.filter (fun b => E b x)).card
  · simp only [if_pos hx]
    have hh : (K.choose k : ℝ) ≤ ((s.filter (fun b => E b x)).card.choose k : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose k hx)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hh (hw x)
  · simp only [if_neg hx,mul_zero]
    exact mul_nonneg (hw x) (Nat.cast_nonneg _)

variable {I A : Type*} [Fintype I] [Fintype A] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem polynomial_factor_count_binomial_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ K k : ℕ) (hk : k ≤ K) (F : A → ∀ i, (ZMod (q i))[X])
    (hF : ∀ a i, (F a i).Monic) (hF0 : ∀ a i, (F a i).coeff 0 ≠ 0)
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree)
    (hℓ : ∀ a i, (F a i).natDegree ≤ ℓ) (hm : k*ℓ ≤ m) (s : Finset A) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => K ≤ (s.filter (fun b => ∀ i, F b i ∣ monicPolynomial a)).card) ≤
      (((∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹)^k)/(k.factorial : ℝ) +
        jointBoundedDiscrepancy q p n m)/(K.choose k : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.choose_pos hk : (0 : ℝ) < K.choose k)).mpr
  have he := elementaryWeight_le_power_div_factorial s
    (fun b => (inv_pos.mpr (degreeNorm_pos q (fun i => (F b i).natDegree))).le) k
  have h1 := choose_mul_eventMass_count_ge_le_moment
    (w := vectorMass (fun _ : Fin n => p)) (vectorMass_nonneg (fun _ a => hp a)) s
    (fun b a => ∀ i, F b i ∣ monicPolynomial a) K k
  have h2 := polynomial_intersectionMoment_le (p := p) q n m ℓ k F hF hF0 hc hn hℓ hm s
  convert (mul_comm _ _).le.trans (h1.trans (h2.trans (add_le_add he le_rfl))) using 1
  congr
  funext a
  apply congrArg (fun c : ℕ => K ≤ c)
  apply congrArg Finset.card
  ext b
  simp only [mem_filter]

/-- A geometric tail at a threshold arbitrarily close to the reciprocal-prime
mean, with a separate moment order and only one actual discrepancy error. -/
theorem polynomial_factor_count_geometric_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ K k : ℕ) (hk : k ≤ K) (F : A → ∀ i, (ZMod (q i))[X])
    (hF : ∀ a i, (F a i).Monic) (hF0 : ∀ a i, (F a i).coeff 0 ≠ 0)
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree)
    (hℓ : ∀ a i, (F a i).natDegree ≤ ℓ) (hm : k*ℓ ≤ m) (s : Finset A)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hmean : (∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹) ≤
      θ*(K+1-k : ℕ)) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => K ≤ (s.filter (fun b => ∀ i, F b i ∣ monicPolynomial a)).card) ≤
      θ^k+jointBoundedDiscrepancy q p n m := by
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hchoose : (0 : ℝ) < K.choose k := by exact_mod_cast Nat.choose_pos hk
  have hchoose1 : (1 : ℝ) ≤ K.choose k := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hk)
  have hpow := pow_le_pow_left₀ (sum_nonneg (fun b _ =>
    (inv_pos.mpr (degreeNorm_pos q (fun i => (F b i).natDegree))).le)) hmean k
  have hcNat : (K+1-k)^k ≤ k.factorial*K.choose k := by
    simpa only [← Nat.descFactorial_eq_factorial_mul_choose] using K.pow_sub_le_descFactorial k
  have hcReal : ((K+1-k : ℕ) : ℝ)^k ≤ (k.factorial : ℝ)*(K.choose k : ℝ) := by
    exact_mod_cast hcNat
  have hmain : (∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹)^k /
      (k.factorial : ℝ) ≤ θ^k*(K.choose k : ℝ) := by
    apply (div_le_iff₀ hfac).mpr
    calc
      _ ≤ θ^k*((K+1-k : ℕ) : ℝ)^k := by simpa only [mul_pow] using hpow
      _ ≤ θ^k*((k.factorial : ℝ)*(K.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left hcReal (pow_nonneg hθ k)
      _ = _ := by ring
  have herror := le_mul_of_one_le_right (jointBoundedDiscrepancy_nonneg q p n m) hchoose1
  apply (polynomial_factor_count_binomial_tail q hp n m ℓ K k hk F hF hF0 hc hn hℓ hm s).trans
  apply (div_le_iff₀ hchoose).mpr
  calc
    _ ≤ θ^k*(K.choose k : ℝ)+jointBoundedDiscrepancy q p n m*(K.choose k : ℝ) :=
      add_le_add hmain herror
    _ = _ := by ring

omit [Fintype A] in
/-- A complete finite upper-tail estimate for the total number of distinct
unit-constant small prime factors in all selected residue fields. -/
theorem joint_small_factor_count_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ K k : ℕ) (hk : k ≤ K) (hm : k*ℓ ≤ m) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => K ≤ ((univ : Finset (PrimeAtom q ℓ)).filter
        (fun b => ∀ i, primeAtom q ℓ b i ∣ monicPolynomial a)).card) ≤
      ((Fintype.card I*(1+Real.log ℓ))^k/(k.factorial : ℝ) +
        jointBoundedDiscrepancy q p n m)/(K.choose k : ℝ) := by
  have hh := polynomial_factor_count_binomial_tail q hp n m ℓ K k hk (primeAtom q ℓ)
    (primeAtom_monic q ℓ) (primeAtom_const_ne_zero q ℓ) (primeAtom_coprime q ℓ)
    (primeAtom_nonconstant q ℓ) (primeAtom_degree_le q ℓ) hm univ
  have hs := sum_primeAtom_reciprocal_le_log q ℓ
  have hpw := pow_le_pow_left₀ (sum_nonneg (fun b _ =>
    (inv_pos.mpr (degreeNorm_pos q (fun i => (primeAtom q ℓ b i).natDegree))).le)) hs k
  exact hh.trans (div_le_div_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right hpw (Nat.cast_nonneg _)) le_rfl)
    (Nat.cast_nonneg _))

end TaylorGalois.RandomPolynomial
