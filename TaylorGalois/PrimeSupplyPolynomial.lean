import TaylorGalois.PrimeSupplyLoss
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Irreducibility with polynomial weights and a finite exceptional prefix

Clear the denominators of a fixed rational polynomial uniformly.
Only primes dividing the top evaluation can obstruct the two-edge
argument, since the distinguished index is congruent to −a/b and
the polynomial is assumed nonzero there.
-/

open Finset Filter Polynomial
open scoped Topology Classical

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply

variable {a : ℤ} {b n p j : ℕ} {u : ℕ → ℚ}

/-- One denominator clears every integral evaluation. -/
theorem evaluation_bound (P : ℚ[X]) :
    ∃ D M d : ℕ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ z : ℤ, D * P.eval (n:ℚ) = (z:ℚ) ∧ z.natAbs ≤ M * n^d := by
  induction P using Polynomial.induction_on' with
  | monomial k c =>
    refine ⟨c.den, c.num.natAbs, k, c.den_pos, fun n _ => ⟨c.num * n^k, ?_, ?_⟩⟩
    · rw [eval_monomial, ← mul_assoc, Rat.den_mul_eq_num]
      push_cast
      rfl
    · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  | add P Q hp hq =>
    obtain ⟨D, M, d, hD, hp⟩ := hp
    obtain ⟨E, N, e, hE, hq⟩ := hq
    refine ⟨D*E, E*M + D*N, max d e, mul_pos hD hE, ?_⟩
    intro n hn
    obtain ⟨x, hx, hmx⟩ := hp n hn
    obtain ⟨y, hy, hny⟩ := hq n hn
    refine ⟨E*x + D*y, ?_, ?_⟩
    · rw [eval_add]
      push_cast
      rw [← hx, ← hy]
      ring
    · refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        add_mul, mul_assoc, mul_assoc]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (hmx.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hn (le_max_left _ _)))))
        (Nat.mul_le_mul_left _ (hny.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hn (le_max_right _ _)))))

private theorem polynomial_le_exp (M d K : ℕ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, M * n^d ≤ 2^(n/K) := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2*(d+1)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (N*K),
    eventually_ge_atTop ((2*K)*K)] with n hm hn hl
  have hle : n ≤ (n/K)^2 := by
    have hk : 2*K ≤ n/K := (Nat.le_div_iff_mul_le hK).mpr hl
    rw [sq]
    apply le_trans _ (Nat.mul_le_mul_right _ hk)
    have hkn : n/K + 1 ≤ 2 * (n/K) := by omega
    exact (Nat.lt_mul_div_succ n hK).le.trans
      ((Nat.mul_le_mul_left K hkn).trans (by rw [← mul_assoc, mul_comm K 2]))
  have hexp : (n/K : ℕ)^(2*(d+1)) ≤ 2^(n/K) := by
    have h := (div_lt_one (by positivity : (0:ℝ) < 2^(n/K))).mp (hN (n/K) ((Nat.le_div_iff_mul_le hK).mpr hn))
    exact_mod_cast h.le
  rw [pow_mul] at hexp
  exact (Nat.mul_le_mul_right _ hm).trans (by rw [← pow_succ']; exact (Nat.pow_le_pow_left hle _).trans hexp)

private theorem val_of_integer {D : ℕ} (hD : 0 < D) (hp : p.Prime)
    (hl : D < p) {q : ℚ} {z : ℤ} (hz : D*q = (z:ℚ)) :
    padicValRat p q = (padicValInt p z : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : q = 0
  · subst q
    have hz' : z = 0 := by simpa using hz.symm
    simp [hz']
  rw [← padicValRat.of_int, ← hz, padicValRat.mul (by positivity) h,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hD hl)]
  simp

private theorem val_unit {q : ℚ} (hq : q ≠ 0) (hp : q.num.natAbs + q.den < p) :
    padicValRat p q = 0 := by
  have hn := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have h₁ := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn)
    (show q.num.natAbs < p by omega)
  have h₂ := Nat.not_dvd_of_pos_of_lt q.den_pos (show q.den < p by omega)
  simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd h₁,
    padicValNat.eq_zero_of_not_dvd h₂]

private theorem special_val (w : Witness a b n p j) (hb : 0 < b) :
    (j:ℚ) - (-(a:ℚ)/b) ≠ 0 ∧ padicValRat p ((j:ℚ) - (-(a:ℚ)/b)) = 1 := by
  have : Fact p.Prime := ⟨w.prime⟩
  have hb' : (b:ℚ) ≠ 0 := by positivity
  obtain ⟨c, hc, h⟩ := w.special
  have hc' : (c:ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hc (h.symm ▸ dvd_zero _))
  have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.prime.ne_zero
  have hd : ¬p ∣ b := by exact_mod_cast w.b_unit
  have hcast : (a:ℚ) + b * j = c * (p:ℚ) := by exact_mod_cast h
  rw [show (j:ℚ) - (-(a:ℚ)/b) = c * (p:ℚ) / b by rw [← hcast]; field_simp; ring]
  refine ⟨div_ne_zero (mul_ne_zero hc' hp') hb', ?_⟩
  rw [padicValRat.div (mul_ne_zero hc' hp') hb', padicValRat.mul hc' hp',
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hc, padicValRat.self w.prime.one_lt,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
  simp

/-- For every large prime the polynomial value at a witness index is a unit. -/
theorem special_unit (hb : 0 < b) (P : ℚ[X]) (hP : P.eval (-(a:ℚ)/b) ≠ 0) :
    ∃ H : ℕ, ∀ n p j, H ≤ n → Witness a b n p j → P.eval (j:ℚ) ≠ 0 →
      padicValRat p (P.eval (j:ℚ)) = 0 := by
  let x := -(a:ℚ)/b
  obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := x)
  obtain ⟨D, M, d, hD, hval⟩ := evaluation_bound Q
  refine ⟨max D ((P.eval x).num.natAbs + (P.eval x).den), ?_⟩
  intro n p j hn w hne
  have : Fact p.Prime := ⟨w.prime⟩
  have hpx : padicValRat p (P.eval x) = 0 :=
    val_unit hP ((le_max_right _ _).trans_lt (hn.trans_lt w.large))
  have he : P.eval (j:ℚ) = P.eval x + ((j:ℚ)-x)*Q.eval (j:ℚ) := by
    have h := congrArg (fun R : ℚ[X] => R.eval (j:ℚ)) hQ
    simp only [eval_sub,eval_C,eval_mul,eval_X] at h
    exact (sub_eq_iff_eq_add'.mp h)
  by_cases hz : Q.eval (j:ℚ) = 0
  · rwa [he, hz, mul_zero, add_zero]
  obtain ⟨z, hZ, _⟩ := hval j w.pos
  have hvalQ : 0 ≤ padicValRat p (Q.eval (j:ℚ)) := by
    rw [val_of_integer hD w.prime ((le_max_left _ _).trans_lt (hn.trans_lt w.large)) hZ]
    exact Int.natCast_nonneg _
  obtain ⟨hh, hv⟩ := special_val w hb
  rw [he] at hne ⊢
  rw [padicValRat.add_eq_of_lt hne hP (mul_ne_zero hh hz) ?_, hpx]
  rw [padicValRat.mul hh hz, hv, hpx]
  omega

/-- All interior weights are integral at primes above n. After a bounded
number of prime losses the three required weights are units as well.
Both the cardinality and product estimates hold for the same set E. -/
theorem eventually_good {K : ℕ} (hK : 0 < K) (hb : 0 < b) (P : ℚ[X]) (r : ℕ)
    (hP : P.eval (-(a:ℚ)/b) ≠ 0) (hu : ∀ i, u i ≠ 0)
    (he : ∀ᶠ i : ℕ in atTop, u i = P.eval (i:ℚ) / (i.factorial:ℚ)^r) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ E : Finset ℕ,
      (∀ p ∈ E, p.Prime ∧ n < p) ∧ E.card ≤ d ∧ (∏ p ∈ E, p) ≤ 2^(n/K) ∧
      ∀ p j, p ∉ E → Witness a b n p j → GoodWeights n p j u := by
  obtain ⟨D, M, d, hD, hbound⟩ := evaluation_bound P
  obtain ⟨H, hH⟩ := special_unit hb P hP
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop 1))
  let size := fun i => (u i).num.natAbs + (u i).den
  have hne (i : ℕ) (hi : J ≤ i) : P.eval (i:ℚ) ≠ 0 := by
    intro hz
    exact hu i (by rw [(hJ i hi).1, hz, zero_div])
  refine ⟨d, ?_⟩
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop H,
    eventually_ge_atTop ((range J).sup size), eventually_ge_atTop J, eventually_ge_atTop M,
    polynomial_le_exp M d K hK] with n hnD hnH hnS hnJ hnM hnE
  obtain ⟨z, hz, hm⟩ := hbound n (hJ n hnJ).2
  have hz₀ : z ≠ 0 := by
    intro h
    exact mul_ne_zero (by positivity : (D:ℚ) ≠ 0) (hne n hnJ) (by rw [hz, h]; simp)
  have hzpos := Int.natAbs_pos.mpr hz₀
  let E := z.natAbs.primeFactors.filter fun p => n < p
  have hE (p : ℕ) (hp : p ∈ E) : p.Prime ∧ n < p :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hEd : E.card ≤ d := by
    have hpow : z.natAbs ≤ n^(d+1) := by
      rw [pow_succ']
      exact hm.trans (Nat.mul_le_mul_right _ hnM)
    refine le_trans ?_ (lost_primes hzpos.ne' hpow E hE)
    apply card_le_card
    exact fun p hp => mem_filter.mpr ⟨hp, Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hEc : (∏ p ∈ E, p) ≤ z.natAbs :=
    le_trans (prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos))
      (Nat.le_of_dvd hzpos (Nat.prod_primeFactors_dvd _))
  refine ⟨E, hE, hEd, hEc.trans (hm.trans hnE), ?_⟩
  intro p j hp w
  have : Fact p.Prime := ⟨w.prime⟩
  have hpD := hnD.trans_lt w.large
  have hv (i : ℕ) (hi : i < J) : padicValRat p (u i) = 0 :=
    val_unit (hu i) ((le_sup (f := size) (mem_range.mpr hi)).trans_lt (hnS.trans_lt w.large))
  have hw (i : ℕ) (hi : J ≤ i) (hin : i ≤ n) :
      padicValRat p (u i) = padicValRat p (P.eval (i:ℚ)) := by
    have hdf : ¬ p ∣ i.factorial := mt w.prime.dvd_factorial.mp (hin.trans_lt w.large).not_ge
    rw [(hJ i hi).1, padicValRat.div (hne i hi)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr i.factorial_ne_zero)), padicValRat.pow,
      padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hdf]
    simp
  constructor
  · intro i hi
    rcases lt_or_ge i J with he' | he'
    · exact (hv i he').ge
    obtain ⟨x, hx, _⟩ := hbound i (hJ i he').2
    rw [hw i he' hi, val_of_integer hD w.prime hpD hx]
    exact Int.natCast_nonneg _
  · intro i hi
    have hJ₁ : 1 ≤ J := (hJ J le_rfl).2
    rcases hi with rfl|rfl|rfl
    · exact hv 0 hJ₁
    · rcases lt_or_ge i J with he' | he'
      · exact hv i he'
      rw [hw i he' w.le]
      exact hH n p i hnH w (hne i he')
    · have hnd : ¬ p ∣ z.natAbs := by
        intro hd
        exact hp (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨w.prime, hd, hzpos.ne'⟩, w.large⟩)
      rw [hw _ hnJ le_rfl, val_of_integer hD w.prime hpD hz,
        padicValInt.eq_zero_of_not_dvd (mt Int.natCast_dvd.mp hnd)]
      rfl

/-- Eventual irreducibility for reciprocal rows with arbitrary eventual
polynomial weights, including division by powers of factorials. -/
theorem eventually_irreducible_rows (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (P : ℚ[X]) (r : ℕ)
    (hP : P.eval (-(a:ℚ)/b) ≠ 0) (hu : ∀ i, u i ≠ 0)
    (he : ∀ᶠ i : ℕ in atTop, u i = P.eval (i:ℚ) / (i.factorial:ℚ)^r) :
    ∀ᶠ n : ℕ in atTop, Irreducible ((row a b n u).map (Rat.castHom F)) := by
  obtain ⟨_, hw⟩ := eventually_good (by decide : 0 < 32) (by omega : 0 < b) P r hP hu he
  filter_upwards [hw, eventually_ge_atTop (bound a b 0), eventually_unramifiedAbove F]
    with n hg hn hF
  obtain ⟨E, hE, _, hl, hgood⟩ := hg
  have hs : (∅ : Finset ℕ).card + 3 ≤ n.sqrt := by
    rw [card_empty]
    apply Nat.le_sqrt.mpr
    unfold bound at hn
    omega
  exact row_irreducible_of_good_weights F h hb hn hF (fun i _ => hu i)
    (fun p hp => (hE p hp).1) hl hs (fun p j _ hp _ w => hgood p j hp w)

/-- Normalize the coefficients of Corollary 4.13 without changing
any Taylor polynomial. The normalization includes the finite prefix. -/
theorem normalize_sections (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (P : ℚ[X]) (r : ℕ) (hP : P.eval (-(a:ℚ)/b) ≠ 0)
    (v : ℕ → ℚ) (hv : ∀ i, v i ≠ 0)
    (he : ∀ᶠ i : ℕ in atTop,
      v i = P.eval (i:ℚ) / (((a:ℚ)/b + i) * (i.factorial:ℚ)^r)) :
    ∃ (Q : ℚ[X]) (w : ℕ → ℚ), Q.eval (-(a:ℚ)/b) ≠ 0 ∧
      (∀ i, w i ≠ 0) ∧ (∀ᶠ i : ℕ in atTop, w i = Q.eval (i:ℚ) / (i.factorial:ℚ)^r) ∧
      ∀ n, row a b n w = ∑ i ∈ range (n+1), monomial i (v i) := by
  let s := (a:ℚ)/b
  have hs : ∀ i : ℕ, s+i ≠ 0 :=
    Binomial.admissible_rat ℚ (by omega) (nonintegral h hb)
  have hs₀ : s ≠ 0 := by simpa using hs 0
  let w := fun i : ℕ => v i * (s+i) / s
  refine ⟨C s⁻¹ * P, w, ?_, fun i => div_ne_zero (mul_ne_zero (hv i) (hs i)) hs₀, ?_, ?_⟩
  · rw [eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hs₀) hP
  · filter_upwards [he] with i hi
    change v i = P.eval (i:ℚ) / ((s+i) * (i.factorial:ℚ)^r) at hi
    have hsi := hs i
    unfold w
    rw [hi, eval_mul, eval_C]
    field_simp
  · intro n
    refine sum_congr rfl fun i _ => ?_
    congr 1
    have hb' : (b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsi := hs i
    have had : (a:ℚ) + b*i = b*(s+i) := by unfold s; field_simp
    push_cast
    rw [had, show (a:ℚ) = b*s by unfold s; field_simp]
    unfold w
    field_simp

/-- Eventual irreducibility in Corollary 4.13 with arbitrary nonzero
rational initial coefficients. -/
theorem eventually_irreducible (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (P : ℚ[X]) (r : ℕ) (hP : P.eval (-(a:ℚ)/b) ≠ 0)
    (v : ℕ → ℚ) (hv : ∀ i, v i ≠ 0)
    (he : ∀ᶠ i : ℕ in atTop,
      v i = P.eval (i:ℚ) / (((a:ℚ)/b + i) * (i.factorial:ℚ)^r)) :
    ∀ᶠ n : ℕ in atTop, Irreducible
      ((∑ i ∈ range (n+1), monomial i (v i)).map (Rat.castHom F)) := by
  obtain ⟨Q, w, hQ, hw, htail, hrow⟩ := normalize_sections h hb P r hP v hv he
  filter_upwards [eventually_irreducible_rows F h hb Q r hQ hw htail] with n hn
  rwa [← hrow n]

end TaylorGalois.Reciprocal.PolynomialWeights
