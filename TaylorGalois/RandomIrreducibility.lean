import TaylorGalois.RandomLargeFactorEvents
import TaylorGalois.RandomCommonDegreeWindows
import TaylorGalois.RandomWindowAsymptotics
import TaylorGalois.RandomXAdicLog
import TaylorGalois.RandomMonicRowBridge

/-!
# Power-saving irreducibility for certified bounded coefficient laws

Small integer factors, the actual four-prime common-degree sieve, geometric
X-adic errors, and the proved rapid averaged discrepancy are combined here.
The uniform law from 35 letters and a positive law from 26 letters have an
unconditional power-saving rational reducibility bound. The starting degree
may depend on the law. No Galois-group containment conclusion is asserted.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped Classical BigOperators Topology

/-- The fixed coefficient in the eventual reducibility estimate. -/
def irreducibilityConstant : ℝ := 13+windowSummationConstant smoothDegreeConstant

theorem irreducibilityConstant_pos : 0 < irreducibilityConstant := by
  have hh := windowSummationConstant_nonneg
    (show 0≤smoothDegreeConstant by unfold smoothDegreeConstant; positivity)
  unfold irreducibilityConstant
  linarith

private theorem moment_le_sieveOrder {ℓ : ℕ} (hlog : 1000≤Real.log ℓ) :
    smoothMomentOrder ℓ ≤ commonDegreeSieveOrder ℓ := by
  have hh : (smoothMomentOrder ℓ:ℝ) ≤ Real.log ℓ/200 :=
    Nat.floor_le (by linarith)
  have hc : 12*(1+Real.log ℓ)≤(commonDegreeSieveOrder ℓ:ℝ) := Nat.le_ceil _
  have : (smoothMomentOrder ℓ:ℝ)≤commonDegreeSieveOrder ℓ := by linarith
  exact_mod_cast this

private theorem one_le_sieveOrder {ℓ : ℕ} (hlog : 1000≤Real.log ℓ) :
    1≤commonDegreeSieveOrder ℓ := by
  have hh : 12*(1+Real.log ℓ)≤(commonDegreeSieveOrder ℓ:ℝ) := Nat.le_ceil _
  have : (1:ℝ)≤commonDegreeSieveOrder ℓ := by linarith
  exact_mod_cast this

/-- The actual large shifted factor event has the window-summation decay.
Closed discrepancy suppliers are used in the final laws below. -/
theorem large_shifted_eventually_le {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime] {p : Fin L → ℝ} (hp : ∀ a,0≤p a)
    {S : ℝ} (hS : 0<S)
    (hrapid : Tendsto (fun n : ℕ => (n:ℝ)^40*jointBoundedDiscrepancy q p n
      (n/2+⌈(n:ℝ)^(24/25:ℝ)⌉₊)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ d ∈ Icc (⌊(n:ℝ)^(1/10:ℝ)⌋₊+1) (n/2),
          jointShiftedUnitFactorDegreeEvent q d ⌈S*(1+Real.log n)⌉₊ a) ≤
        windowSummationConstant smoothDegreeConstant*(n:ℝ)^(-1/1000000:ℝ) := by
  have hC : 0≤smoothDegreeConstant := by unfold smoothDegreeConstant; positivity
  have hnum := eventually_dyadic_window_expression_le hC hS
    (fun n => jointBoundedDiscrepancy_nonneg q p n _) hrapid
  filter_upwards [eventually_smoothWindow_budgets S hS,hnum] with n hbudget hnum
  let K₀ := ⌊(n:ℝ)^(1/10:ℝ)⌋₊+1
  let σ := ⌈S*(1+Real.log n)⌉₊
  let m := n/2+⌈(n:ℝ)^(24/25:ℝ)⌉₊
  have hcover := large_shifted_mass_le_dyadic q hp (K := K₀) (by omega) σ (n := n)
  apply hcover.trans
  apply le_trans _ hnum
  apply sum_le_sum
  intro j hj
  let K := 2^j*K₀
  let ℓ := smoothWindowCutoff n K
  have hKlo : K₀≤K := by
    simpa only [one_mul] using Nat.mul_le_mul_right K₀
      (one_le_pow₀ (by decide : 1≤(2:ℕ)))
  have hKhi : K≤n := (mem_filter.mp hj).2
  obtain ⟨hℓ,hlog,hsmall,hcap⟩ := hbudget K hKlo hKhi
  change smoothWindowBudget ℓ+σ≤K at hsmall
  change smoothWindowBudget ℓ≤⌈(n:ℝ)^(24/25:ℝ)⌉₊ at hcap
  have hbm : smoothWindowBudget ℓ≤m := by dsimp only [m]; omega
  have hv : 1 ≤ commonDegreeSieveOrder ℓ := one_le_sieveOrder hlog
  have hmoment := moment_le_sieveOrder hlog
  have hell : ℓ≤2*commonDegreeSieveOrder ℓ*ℓ := by
    simpa only [one_mul] using Nat.mul_le_mul_right ℓ
      (show 1 ≤ 2*commonDegreeSieveOrder ℓ by omega)
  have hmdeg : smoothDegreeCap ℓ+ℓ≤m :=
    (Nat.add_le_add_left hell _).trans hbm
  have hmmul : 2*ℓ*smoothMomentOrder ℓ≤m := by
    calc
      _ = 2*smoothMomentOrder ℓ*ℓ := by ring
      _ ≤ 2*commonDegreeSieveOrder ℓ*ℓ :=
        Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_left 2 hmoment)
      _ ≤ smoothWindowBudget ℓ := by unfold smoothWindowBudget; omega
      _ ≤ _ := hbm
  have hw := common_degree_window_mass_le q hp n m ℓ K σ hℓ hlog hmdeg hmmul
    (fun d hd _ r i => by
      have hlo := (mem_Ico.mp hd).1
      have hr := (r i).isLt
      change smoothWindowBudget ℓ≤d-(r i).val
      omega)
    (fun d _ hd r i => by
      have hs := Nat.sub_le d (r i).val
      dsimp only [m]
      unfold smoothWindowBudget at hcap
      omega)
  exact hw

/-- Positive laws with the checked rapid discrepancy input have a fixed
power saving for actual rational reducibility. -/
theorem irreducibility_eventually_of_discrepancy {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime] (hL : 2≤L) {p : Fin L → ℝ}
    (hp : ∀ a,0<p a) (hs : ∑ a,p a=1)
    (hrapid : Tendsto (fun n : ℕ => (n:ℝ)^40*jointBoundedDiscrepancy q p n
      (n/2+⌈(n:ℝ)^(24/25:ℝ)⌉₊)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) ≤
        irreducibilityConstant*(n:ℝ)^(-1/1000000:ℝ) := by
  obtain ⟨S,hS,hX⟩ := exists_logarithmic_X_adic_cutoff (by omega : 0<L) hp hs
  have hp0 := fun a => (hp a).le
  filter_upwards [large_shifted_eventually_le q hp0 hS hrapid,
    positive_law_small_integer_factor_eventually hL hp hs,
    eventually_const_log_le_rpow (S+1) (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop 2] with n hlarge hsmall hshift hn
  let σ := ⌈S*(1+Real.log n)⌉₊
  have hnR : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hlog : 0≤Real.log n := Real.log_nonneg hnR
  have hσ : σ≤n := by
    have hc : (σ:ℝ)≤S*(1+Real.log n)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [Real.rpow_one] at hshift
    have : (σ:ℝ)≤n := by nlinarith
    exact_mod_cast this
  have hXsum : (∑ i : Fin 4,zeroResidueMass (q i) p^σ)≤4*(n:ℝ)^(-4:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin 4,(n:ℝ)^(-4:ℝ) := by
        apply sum_le_sum
        intro i _
        exact hX (q i) n Fact.out (by omega)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have hsmall' : eventMass (vectorMass (fun _ : Fin n => p))
      (SmallIntegerFactor (smallIntegerFactorCutoff n))≤9*(n:ℝ)^(-1/1000000:ℝ) := by
    apply hsmall.trans
    calc
      9/(n:ℝ)^(1/10:ℝ) = 9*(n:ℝ)^(-(1/10:ℝ)) := by
        rw [Real.rpow_neg (Nat.cast_nonneg n)]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)) (by norm_num)
  have hXsum' : (∑ i : Fin 4,zeroResidueMass (q i) p^σ)≤4*(n:ℝ)^(-1/1000000:ℝ) :=
    hXsum.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)) (by norm_num))
  have hcover := reducible_mass_le_small_X_and_shifted q hn hp0 hs
    (smallIntegerFactorCutoff n) σ hσ
  calc
    _ ≤ _ := hcover
    _ ≤ 9*(n:ℝ)^(-1/1000000:ℝ)+4*(n:ℝ)^(-1/1000000:ℝ)+
        windowSummationConstant smoothDegreeConstant*(n:ℝ)^(-1/1000000:ℝ) :=
      add_le_add (add_le_add hsmall' hXsum') hlarge
    _ = _ := by unfold irreducibilityConstant; ring

/-- A checkable Fourier condition supplies the discrepancy premise above. -/
theorem positive_law_fourPrime_irreducibility_eventually {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i,q i=210)
    (hL : 2≤L) {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop,
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) ≤
        irreducibilityConstant*(n:ℝ)^(-1/1000000:ℝ) :=
  irreducibility_eventually_of_discrepancy q hL hp hs
    (positive_law_fourPrime_sublinear_discrepancy_rapid q hc hprod hL hp hs h (by norm_num) 40)

/-- The uniform law on the positive alphabet `{1, ..., L}`, for `L ≥ 35`. -/
theorem uniform_law_irreducibility_eventually {L : ℕ} (hL : 35≤L) :
    ∀ᶠ n : ℕ in atTop,
      eventMass (vectorMass (fun _ : Fin n => fun _ : Fin L => (L:ℝ)⁻¹))
        (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) ≤
        irreducibilityConstant*(n:ℝ)^(-1/1000000:ℝ) := by
  have hpos : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have hs : ∑ _ : Fin L,(L:ℝ)⁻¹=1 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  exact irreducibility_eventually_of_discrepancy certifiedPrimes (by omega)
    (fun _ => inv_pos.mpr hpos) hs
    (uniform_law_sublinear_discrepancy_rapid hL (by norm_num) 40)

/-- An actual strictly positive normalized law exists from 26 letters. -/
theorem exists_positive_law_irreducibility {L : ℕ} (hL : 26≤L) :
    ∃ p : Fin L → ℝ, (∀ a,0<p a) ∧ (∑ a,p a=1) ∧
      ∀ᶠ n : ℕ in atTop,
        eventMass (vectorMass (fun _ : Fin n => p))
          (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) ≤
          irreducibilityConstant*(n:ℝ)^(-1/1000000:ℝ) := by
  obtain ⟨p,hp,hs,h⟩ := exists_positive_law_sublinear_discrepancy hL
  exact ⟨p,hp,hs,irreducibility_eventually_of_discrepancy certifiedPrimes
    (by omega) hp hs (h (24/25:ℝ) (by norm_num) 40)⟩

/-- The same theorem for the actual infinite iid word measure. -/
theorem positive_law_fourPrime_iid_irreducibility_eventually {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i,q i=210)
    (hL : 2≤L) {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1)
    (h : Fourier26.FourierTest p) :
    letI : NeZero L := ⟨by omega⟩
    ∀ᶠ n : ℕ in atTop,
      (Alphabet.iid p {w | ¬Irreducible (Alphabet.monicRow w n)}).toReal ≤
        irreducibilityConstant*(n:ℝ)^(-1/1000000:ℝ) := by
  let : NeZero L := ⟨by omega⟩
  filter_upwards [positive_law_fourPrime_irreducibility_eventually q hc hprod hL hp hs h]
    with n hn
  rwa [iid_monicRow_event hp hs n (fun f => ¬Irreducible f)]


/-- Closed uniform-law statement for the infinite iid Taylor-section model. -/
theorem uniform_law_iid_irreducibility_eventually {L : ℕ} (hL : 35≤L) :
    letI : NeZero L := ⟨by omega⟩
    ∀ᶠ n : ℕ in atTop,
      (Alphabet.iid (fun _ : Fin L => (L:ℝ)⁻¹)
        {w | ¬Irreducible (Alphabet.monicRow w n)}).toReal ≤
        irreducibilityConstant*(n:ℝ)^(-1/1000000:ℝ) := by
  let : NeZero L := ⟨by omega⟩
  have hpos : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have hp : ∀ _ : Fin L,0<(L:ℝ)⁻¹ := fun _ => inv_pos.mpr hpos
  have hs : ∑ _ : Fin L,(L:ℝ)⁻¹=1 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  filter_upwards [uniform_law_irreducibility_eventually hL] with n hn
  rwa [iid_monicRow_event hp hs n (fun f => ¬Irreducible f)]

/-- Closed existence statement for the infinite iid Taylor-section model. -/
theorem exists_positive_law_iid_irreducibility {L : ℕ} (hL : 26≤L) :
    letI : NeZero L := ⟨by omega⟩
    ∃ p : Fin L → ℝ, (∀ a,0<p a) ∧ (∑ a,p a=1) ∧
      ∀ᶠ n : ℕ in atTop,
        (Alphabet.iid p {w | ¬Irreducible (Alphabet.monicRow w n)}).toReal ≤
          irreducibilityConstant*(n:ℝ)^(-1/1000000:ℝ) := by
  let : NeZero L := ⟨by omega⟩
  obtain ⟨p,hp,hs,h⟩ := exists_positive_law_irreducibility hL
  refine ⟨p,hp,hs,?_⟩
  filter_upwards [h] with n hn
  rwa [iid_monicRow_event hp hs n (fun f => ¬Irreducible f)]

end TaylorGalois.RandomPolynomial
