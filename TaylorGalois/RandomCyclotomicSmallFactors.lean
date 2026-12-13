import TaylorGalois.RandomQuantitativeFourierGap
import TaylorGalois.RandomSmallFactorAsymptotics
import TaylorGalois.OdlyzkoPoonen.Arithmetic.TotientOrder

/-!
# Cyclotomic small-factor exclusion for positive interval laws

The modulus is D³. Its explicit Fourier gap bounds each cyclotomic-divisor
probability by D⁻³ + exp(-c D³) when D^10 ≤ n. There are at most 2D²
possible cyclotomic orders. This gives a genuine polynomial probability saving
at D=floor(n^(1/10)), without a concentration theorem as a hypothesis.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped BigOperators Classical Topology

/-- An actual cyclotomic integer divisor whose degree is at most D. -/
def SmallCyclotomicFactor {L n : ℕ} (D : ℕ) (a : Fin n → Fin L) : Prop :=
  ∃ k : ℕ, 0<k ∧ k.totient≤D ∧ cyclotomic k ℤ ∣ monicPolynomial (R := ℤ) a

private theorem cyclotomic_factor_mass_le_remainder {L n P k : ℕ} [NeZero P]
    {p : Fin L → ℝ} (hp : ∀ a,0≤p a) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => cyclotomic k ℤ ∣ monicPolynomial (R := ℤ) a) ≤
        remainderProbability p n (cyclotomic k (ZMod P)) 0 := by
  change _ ≤ eventMass (vectorMass (fun _ : Fin n => p))
    (fun a => cyclotomic k (ZMod P) ∣ monicPolynomial (R := ZMod P) a-0)
  apply eventMass_mono (vectorMass_nonneg (fun _ => hp))
  intro a ha
  simpa only [map_cyclotomic_int,map_monicPolynomial,sub_zero] using
    Polynomial.map_dvd (Int.castRingHom (ZMod P)) ha

private theorem cyclotomic_mass_quantitative {L : ℕ} {p : Fin L → ℝ}
    (hp : ∀ a,0≤p a) (hs : ∑ a,p a=1) {c : ℝ} (hc : 0<c) (hc1 : c≤1/4)
    (hgap : ∀ (P : ℕ), ∀ [NeZero P], ∀ ψ : AddChar (ZMod P) ℂ, ψ≠0 →
      ‖coefficientTransform p (residueLetter (P := P)) ψ‖≤1-c/(P:ℝ)^2)
    {n D k : ℕ} (hD : 2≤D) (hsize : D^10≤n) (hk : 0<k) (hkd : k.totient≤D) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => cyclotomic k ℤ ∣ monicPolynomial (R := ℤ) a) ≤
        ((D:ℝ)^3)⁻¹+Real.exp (-c*(D:ℝ)^3) := by
  let P := D^3
  have hD0 : 0<D := by omega
  have hD1 : (1:ℝ)≤D := by exact_mod_cast (by omega : 1≤D)
  have hDR : (0:ℝ)<D := by exact_mod_cast hD0
  have hP0 : 0<P := pow_pos hD0 _
  have hP1 : 1<P := by exact one_lt_pow₀ (by omega : 1<D) (by decide : (3:ℕ)≠0)
  let : NeZero P := ⟨hP0.ne'⟩
  let : Fact (1<P) := ⟨hP1⟩
  have hPR : (0:ℝ)<P := by exact_mod_cast hP0
  have hPR1 : (1:ℝ)≤P := by exact_mod_cast (by omega : 1≤P)
  let β : ℝ := 1-c/(P:ℝ)^2
  have hcP : c/(P:ℝ)^2≤c := div_le_self hc.le (one_le_pow₀ hPR1)
  have hβ : 0≤β := by dsimp [β]; linarith
  have hβ1 : β≤1 := by
    dsimp [β]
    have hh := div_nonneg hc.le (pow_nonneg hPR.le 2)
    linarith
  have hunit : IsUnit ((cyclotomic k (ZMod P)).coeff 0) := by
    by_cases he : k=1
    · subst k
      simp [cyclotomic_one]
    · rw [cyclotomic_coeff_zero _ (by omega)]
      exact isUnit_one
  have hrem := remainderProbability_discrepancy_le hp hs hβ (hgap P)
    (cyclotomic.monic k (ZMod P)) hunit n 0
  rw [natDegree_cyclotomic] at hrem
  have hrem' : remainderProbability p n (cyclotomic k (ZMod P)) 0 ≤
      ((P:ℝ)^k.totient)⁻¹+β^(n/k.totient) := by
    have hh := le_abs_self (remainderProbability p n (cyclotomic k (ZMod P)) 0-
      ((P:ℝ)^k.totient)⁻¹)
    linarith
  have hdegree : 0<k.totient := Nat.totient_pos.mpr hk
  have huniform : ((P:ℝ)^k.totient)⁻¹≤((D:ℝ)^3)⁻¹ := by
    rw [← inv_pow]
    simpa only [P,Nat.cast_pow] using pow_le_of_le_one (inv_nonneg.mpr hPR.le)
      ((inv_le_one₀ hPR).mpr hPR1) hdegree.ne'
  have hcount : D^9≤n/k.totient := by
    apply (Nat.le_div_iff_mul_le hdegree).mpr
    calc
      D^9*k.totient≤D^9*D := Nat.mul_le_mul_left _ hkd
      _ = D^10 := by rw [← pow_succ]
      _ ≤ n := hsize
  have hdecay : β^(n/k.totient)≤Real.exp (-c*(D:ℝ)^3) := by
    calc
      _ ≤ β^(D^9) := pow_le_pow_of_le_one hβ hβ1 hcount
      _ ≤ (Real.exp (-c/(P:ℝ)^2))^(D^9) := by
        apply pow_le_pow_left₀ hβ
        have hh := Real.add_one_le_exp (-c/(P:ℝ)^2)
        dsimp [β]
        simpa only [neg_div,sub_eq_add_neg,add_comm] using hh
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [P]
        push_cast
        field_simp [hDR.ne']
  exact (cyclotomic_factor_mass_le_remainder hp).trans
    (hrem'.trans (add_le_add huniform hdecay))

/-- A finite, unconditional cyclotomic small-factor estimate. -/
theorem positive_law_small_cyclotomic_bound {L : ℕ} (hL : 2≤L)
    {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) :
    ∃ c : ℝ, 0<c ∧ ∀ n D : ℕ, 2≤D → D^10≤n →
      eventMass (vectorMass (fun _ : Fin n => p)) (SmallCyclotomicFactor D) ≤
        2*(D:ℝ)^2*(((D:ℝ)^3)⁻¹+Real.exp (-c*(D:ℝ)^3)) := by
  obtain ⟨c,hc,hc1,hgap⟩ := positive_law_quantitative_fourier_gap hL hp hs
  refine ⟨c,hc,?_⟩
  intro n D hD hsize
  let s := (Icc 1 (2*D^2)).filter (fun k : ℕ => k.totient≤D)
  have hcover (a : Fin n → Fin L) (ha : SmallCyclotomicFactor D a) :
      ∃ k ∈ s, cyclotomic k ℤ ∣ monicPolynomial (R := ℤ) a := by
    obtain ⟨k,hk,hkd,hdiv⟩ := ha
    have horder : k≤2*D^2 := (OdlyzkoPoonen.order_le_two_totient_sq k).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hkd 2))
    exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,horder⟩,hkd⟩,hdiv⟩
  calc
    _ ≤ ∑ k ∈ s,eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => cyclotomic k ℤ ∣ monicPolynomial (R := ℤ) a) :=
      eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ a => (hp a).le)) s _ _ hcover
    _ ≤ ∑ _k ∈ s, (((D:ℝ)^3)⁻¹+Real.exp (-c*(D:ℝ)^3)) := by
      apply sum_le_sum
      intro k hks
      obtain ⟨hk,hkd⟩ := mem_filter.mp hks
      exact cyclotomic_mass_quantitative (fun a => (hp a).le) hs hc hc1 hgap
        hD hsize (mem_Icc.mp hk).1 hkd
    _ = (s.card:ℝ)*(((D:ℝ)^3)⁻¹+Real.exp (-c*(D:ℝ)^3)) := by simp [mul_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : s.card≤2*D^2 := by
        exact (card_filter_le _ _).trans_eq (by simp)
      exact_mod_cast hcard

/-- The cyclotomic probability at the sieve cutoff is eventually at most
8 n^(-1/10), for every strictly positive interval law. -/
theorem positive_law_small_cyclotomic_eventually {L : ℕ} (hL : 2≤L)
    {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) :
    ∀ᶠ n : ℕ in atTop,
      eventMass (vectorMass (fun _ : Fin n => p))
        (SmallCyclotomicFactor (smallIntegerFactorCutoff n)) ≤
          8/(n:ℝ)^(1/10:ℝ) := by
  obtain ⟨c,hc,hbound⟩ := positive_law_small_cyclotomic_bound hL hp hs
  let b := smallIntegerFactorCutoff
  have hbtop : Tendsto (fun n : ℕ => (b n:ℝ)^3) atTop atTop := by
    simpa only [Real.rpow_ofNat,Function.comp_def,b] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3)).comp
        (tendsto_natCast_atTop_atTop.comp smallIntegerFactorCutoff_tendsto)
  have hlim : Tendsto (fun n : ℕ => (b n:ℝ)^3*Real.exp (-c*(b n:ℝ)^3))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hbtop
  filter_upwards [smallIntegerFactorCutoff_tendsto.eventually_ge_atTop 2,
    hlim.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1]
      with n hb hsmall hn
  change 2≤b n at hb
  have hbR : (0:ℝ)<b n := by exact_mod_cast (by omega : 0<b n)
  have hb1 : (1:ℝ)≤b n := by exact_mod_cast (by omega : 1≤b n)
  have hx : (0:ℝ)<(n:ℝ)^(1/10:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0<n)) _
  have hfloor := Nat.lt_floor_add_one ((n:ℝ)^(1/10:ℝ))
  change (n:ℝ)^(1/10:ℝ)<(b n:ℝ)+1 at hfloor
  have hE : Real.exp (-c*(b n:ℝ)^3)≤((b n:ℝ)^3)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (pow_pos hbR _)).mpr
    simpa only [mul_comm] using hsmall
  calc
    _ ≤ 2*(b n:ℝ)^2*(((b n:ℝ)^3)⁻¹+Real.exp (-c*(b n:ℝ)^3)) :=
      hbound n (b n) hb (smallIntegerFactorCutoff_power_bounds n).1
    _ ≤ 2*(b n:ℝ)^2*(2*((b n:ℝ)^3)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4/(b n:ℝ) := by field_simp [hbR.ne']; ring
    _ ≤ 8/(n:ℝ)^(1/10:ℝ) := by
      apply (div_le_div_iff₀ hbR hx).mpr
      linarith

end TaylorGalois.RandomPolynomial
