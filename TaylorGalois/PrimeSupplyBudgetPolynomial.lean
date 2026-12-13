import TaylorGalois.PrimeSupplyBudgetHalf

/-!
# Explicit bounds for the exceptional primes of polynomial weights

Use the homogeneous evaluation K = b^d A(−a/b), without choosing a
denominator for the polynomial quotient by T+a/b. For the initial
coefficients we use a bound on the individual numerators and denominators.
-/

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Finset Polynomial
open scoped Classical

variable {a : ℤ} {b n p j D J r h : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}

/-- Integer evaluation of the homogenized polynomial at (−a,b). -/
def specialNumerator (A : ℤ[X]) (a : ℤ) (b : ℕ) : ℤ :=
  ∑ i ∈ range (A.natDegree+1), A.coeff i * (-a)^i * (b:ℤ)^(A.natDegree-i)

theorem specialNumerator_eq (A : ℤ[X]) (a : ℤ) (hb : 0 < b) :
    (specialNumerator A a b : ℚ) =
      (b:ℚ)^A.natDegree * A.eval₂ (Int.castRingHom ℚ) (-(a:ℚ)/b) := by
  rw [specialNumerator,Int.cast_sum,eval₂_eq_sum_range,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ A.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  push_cast
  rw [div_pow,show (b:ℚ)^A.natDegree = (b:ℚ)^i*b^(A.natDegree-i) by
    rw [← pow_add,Nat.add_sub_of_le hle]]
  simp only [Int.coe_castRingHom]
  field_simp

theorem specialNumerator_mod (A : ℤ[X]) (w : Witness a b n p j) :
    (specialNumerator A a b : ZMod p) = ((A.eval (j:ℤ):ℤ):ZMod p) * (b:ZMod p)^A.natDegree := by
  obtain ⟨c,_,he⟩ := w.special
  have he' := congrArg (fun x : ℤ ↦ (x : ZMod p)) he
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero] at he'
  have hmod : -(a:ZMod p) = (b:ZMod p)*j := (neg_eq_of_add_eq_zero_right he')
  rw [specialNumerator,eval_eq_sum_range,Int.cast_sum,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ A.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  push_cast
  rw [hmod,mul_pow,show (b:ZMod p)^A.natDegree = (b:ZMod p)^i*b^(A.natDegree-i) by
    rw [← pow_add,Nat.add_sub_of_le hle]]
  ring

private theorem not_dvd_special (w : Witness a b n p j)
    (hk : (specialNumerator A a b).natAbs ≤ n) (hk₀ : specialNumerator A a b ≠ 0) :
    ¬(p:ℤ) ∣ A.eval (j:ℤ) := by
  intro hd
  have hzero := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hd
  have hs := specialNumerator_mod A w
  rw [hzero,zero_mul,CharP.intCast_eq_zero_iff] at hs
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hk₀) (hk.trans_lt w.large)
    (Int.natCast_dvd.mp hs)

private theorem top_eval_bound (hh : ∀ i ≤ A.natDegree, (A.coeff i).natAbs ≤ h)
    (hm : (A.natDegree+1)*h ≤ n) (hn : 1 ≤ n) :
    (A.eval (n:ℤ)).natAbs ≤ n^(A.natDegree+1) := by
  rw [eval_eq_sum_range]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (A.natDegree+1), h*n^A.natDegree := by
      refine sum_le_sum fun i hi ↦ ?_
      have hle : i ≤ A.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact Nat.mul_le_mul (hh i hle) (Nat.pow_le_pow_right hn hle)
    _ ≤ _ := by
      rw [sum_const,card_range,smul_eq_mul,← mul_assoc,pow_succ']
      exact Nat.mul_le_mul_right _ hm

/-- A section of the series with coefficients A(i)/(D(s+i)(i!)^r)
outside a prescribed finite prefix. -/
def HasTail (a : ℤ) (b : ℕ) (A : ℤ[X]) (D J r : ℕ) (u : ℕ → ℚ) : Prop :=
  ∀ i : ℕ, J ≤ i →
    u i = ((A.eval (i:ℤ):ℤ):ℚ) / ((D:ℚ) * ((a:ℚ)/b+i) * (i.factorial:ℚ)^r)

private def weights (a : ℤ) (b : ℕ) (u : ℕ → ℚ) (i : ℕ) : ℚ :=
  u i * ((a+(b:ℤ)*i:ℤ):ℚ) / (a:ℚ)

private theorem denom_ne (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (i : ℕ) :
    a+(b:ℤ)*i ≠ 0 := by
  intro hz
  exact nonintegral ha hb ⟨-(i:ℤ),by linarith⟩

private theorem weights_ne (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hu : ∀ i, u i ≠ 0) (i : ℕ) : weights a b u i ≠ 0 := by
  have h₀ : a ≠ 0 := by simpa using denom_ne ha hb 0
  exact div_ne_zero (mul_ne_zero (hu i) (Int.cast_ne_zero.mpr (denom_ne ha hb i)))
    (Int.cast_ne_zero.mpr h₀)

private theorem row_weights (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (n : ℕ) :
    row a b n (weights a b u) = ∑ i ∈ range (n+1), monomial i (u i) := by
  have h₀ : a ≠ 0 := by simpa using denom_ne ha hb 0
  refine sum_congr rfl fun i _ ↦ ?_
  have hi := Int.cast_ne_zero (α:=ℚ) |>.mpr (denom_ne ha hb i)
  have ha' := Int.cast_ne_zero (α:=ℚ) |>.mpr h₀
  congr 1
  unfold weights
  field_simp

private theorem tail_weights (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hD : 0 < D)
    (he : HasTail a b A D J r u) {i : ℕ} (hi : J ≤ i) :
    weights a b u i = ((A.eval (i:ℤ):ℤ):ℚ)*b / ((a:ℚ)*D*(i.factorial:ℚ)^r) := by
  have h₀ : a ≠ 0 := by simpa using denom_ne ha hb 0
  have hbi : (b:ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have ha' := Int.cast_ne_zero (α:=ℚ) |>.mpr h₀
  have had : (a:ℚ)+b*i ≠ 0 := by exact_mod_cast denom_ne ha hb i
  have hsi := Binomial.admissible_rat ℚ (by omega : b ≠ 0) (nonintegral ha hb) i
  unfold weights
  rw [he i hi]
  push_cast
  rw [show (a:ℚ)+b*i = b*((a:ℚ)/b+i) by field_simp]
  field_simp


private theorem tail_ne (hu : ∀ i, u i ≠ 0) (he : HasTail a b A D J r u)
    {i : ℕ} (hi : J ≤ i) : A.eval (i:ℤ) ≠ 0 := by
  intro hz
  exact hu i (by rw [he i hi,hz]; simp)

private theorem tail_val (w : Witness a b n p j) (ha : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hD : 0 < D) (hD' : D ≤ n) (hu : ∀ i, u i ≠ 0)
    (he : HasTail a b A D J r u) {i : ℕ} (hi : J ≤ i) (hi' : i ≤ n) :
    padicValRat p (weights a b u i) = (padicValInt p (A.eval (i:ℤ)):ℤ) := by
  have : Fact p.Prime := ⟨w.prime⟩
  have hb' : 0 < b := by omega
  have ha' : a ≠ 0 := by simpa using denom_ne ha hb 0
  have hA := Int.cast_ne_zero (α:=ℚ) |>.mpr (tail_ne hu he hi)
  have hb₀ : ¬p ∣ b := by exact_mod_cast w.b_unit
  have hD₀ := Nat.not_dvd_of_pos_of_lt hD (hD'.trans_lt w.large)
  have hf₀ : ¬p ∣ i.factorial :=
    mt w.prime.dvd_factorial.mp (hi'.trans_lt w.large).not_ge
  rw [tail_weights ha hb hD he hi,padicValRat.div (by positivity) (by positivity),
    padicValRat.mul hA (by positivity),padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (Int.cast_ne_zero.mpr ha') (by positivity),padicValRat.pow,
    padicValRat.of_int,padicValRat.of_int,padicValRat.of_nat,padicValRat.of_nat,
    padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hb₀,
    padicValNat.eq_zero_of_not_dvd hD₀,padicValNat.eq_zero_of_not_dvd hf₀,
    padicValInt.eq_zero_of_not_dvd w.a_unit]
  simp

private theorem prefix_val (w : Witness a b n p j) (ha : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hu : ∀ i, u i ≠ 0) (hJ : a.natAbs + b*J ≤ n)
    (hpre : ∀ i < J, (u i).num.natAbs ≤ n ∧ (u i).den ≤ n)
    {i : ℕ} (hi : i < J) : padicValRat p (weights a b u i) = 0 := by
  have : Fact p.Prime := ⟨w.prime⟩
  have ha' : a ≠ 0 := by simpa using denom_ne ha hb 0
  have hni := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (hu i)))
  have hnum := Nat.not_dvd_of_pos_of_lt hni ((hpre i hi).1.trans_lt w.large)
  have hden := Nat.not_dvd_of_pos_of_lt (u i).den_pos ((hpre i hi).2.trans_lt w.large)
  have hv : padicValRat p (u i) = 0 := by
    simp [padicValRat,padicValInt,padicValNat.eq_zero_of_not_dvd hnum,
      padicValNat.eq_zero_of_not_dvd hden]
  have hnd : ¬(p:ℤ) ∣ a+(b:ℤ)*i := by
    rw [Int.natCast_dvd]
    apply Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (denom_ne ha hb i))
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _) (lt_of_le_of_lt _ (hJ.trans_lt w.large))
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi.le) _
  have hneq := Int.cast_ne_zero (α:=ℚ) |>.mpr (denom_ne ha hb i)
  unfold weights
  rw [padicValRat.div (mul_ne_zero (hu i) hneq) (Int.cast_ne_zero.mpr ha'),
    padicValRat.mul (hu i) hneq,hv,padicValRat.of_int,padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd hnd,padicValInt.eq_zero_of_not_dvd w.a_unit]
  simp


/-- Height of the integral coefficient polynomial, measured in the
usual maximum norm. -/
noncomputable def height (A : ℤ[X]) : ℕ :=
  (range (A.natDegree+1)).sup (fun i ↦ (A.coeff i).natAbs)

private theorem height_bound (A : ℤ[X]) (i : ℕ) (hi : i ≤ A.natDegree) :
    (A.coeff i).natAbs ≤ height A :=
  le_sup (f := fun i ↦ (A.coeff i).natAbs) (mem_range.mpr (Nat.lt_succ_iff.mpr hi))

private theorem explicit_exclusions
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a b A D J r u)
    (hk₀ : specialNumerator A a b ≠ 0)
    (hn : 1 ≤ n) (hD' : D ≤ n) (hJ : a.natAbs+b*J ≤ n)
    (hk : (specialNumerator A a b).natAbs ≤ n)
    (hA : (A.natDegree+1)*height A ≤ n)
    (hpre : ∀ i < J, (u i).num.natAbs ≤ n ∧ (u i).den ≤ n) :
    ∃ E : Finset ℕ, E.card ≤ A.natDegree ∧
      ∀ p j, p ∉ E → Witness a b n p j → GoodWeights n p j (weights a b u) := by
  have hJn : J ≤ n := (Nat.le_mul_of_pos_left J (by omega : 0 < b)).trans (by omega)
  let M := (A.eval (n:ℤ)).natAbs
  have hm : M ≠ 0 := Int.natAbs_ne_zero.mpr (tail_ne hu he hJn)
  let E := M.primeFactors.filter fun p ↦ n < p
  have hp (p : ℕ) (hp : p ∈ E) : p.Prime ∧ n < p :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have hc : E.card ≤ A.natDegree := by
    refine le_trans ?_ (lost_primes hm (top_eval_bound (height_bound A) hA hn) E hp)
    apply card_le_card
    exact fun p hp ↦ mem_filter.mpr ⟨hp,Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩
  refine ⟨E,hc,?_⟩
  intro p j hout w
  have htail := fun i (hi : J ≤ i) (hi' : i ≤ n) ↦
    tail_val w ha hb hD hD' hu he hi hi'
  have hinit := fun i (hi : i < J) ↦ prefix_val w ha hb hu hJ hpre hi
  constructor
  · intro i hi
    rcases lt_or_ge i J with hi'|hi'
    · exact (hinit i hi').ge
    · rw [htail i hi' hi]
      exact Int.natCast_nonneg _
  · intro i hi
    rcases lt_or_ge i J with hi'|hi'
    · exact hinit i hi'
    rw [htail i hi' (by have := w.le; omega)]
    suffices ¬(p:ℤ) ∣ A.eval (i:ℤ) by rw [padicValInt.eq_zero_of_not_dvd this]; rfl
    rcases hi with rfl|rfl|rfl
    · rw [Int.natCast_dvd]
      apply Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (tail_ne hu he hi'))
      apply lt_of_le_of_lt _ w.large
      rw [Nat.cast_zero,← coeff_zero_eq_eval_zero]
      exact (height_bound A 0 (Nat.zero_le _)).trans
        ((Nat.le_mul_of_pos_left _ (by positivity : 0 < A.natDegree+1)).trans hA)
    · exact not_dvd_special w hk hk₀
    · intro hd
      exact hout (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨w.prime,Int.natCast_dvd.mp hd,hm⟩,w.large⟩)


/-- Largest numerator or denominator in the exceptional prefix. -/
noncomputable def prefixHeight (u : ℕ → ℚ) (J : ℕ) :=
  (range J).sup fun i ↦ max (u i).num.natAbs (u i).den

variable (F : Type*) [Field F] [NumberField F]

/-- An explicit threshold. Its terms bound the unramified prime supply,
the exceptional prefix, the special evaluation, and the height and
degree of the top evaluation. It is independent of the factorial power. -/
noncomputable def explicitThreshold (a : ℤ) (b : ℕ) (A : ℤ[X]) (D J : ℕ) (u : ℕ → ℚ) : ℕ :=
  max (bound a b 0) (max (ramificationBound F) (max D (max (a.natAbs+b*J)
    (max (specialNumerator A a b).natAbs (max ((A.natDegree+2)^2)
      (max ((A.natDegree+1)*height A) (prefixHeight u J)))))))

/-- Effective irreducibility in every denominator and effective
alternating containment and odd-degree symmetry in denominator two. -/
theorem at_explicitThreshold
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a b A D J r u)
    (hk₀ : specialNumerator A a b ≠ 0)
    (hn : explicitThreshold F a b A D J u ≤ n) :
    let g := (∑ i ∈ range (n+1), monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ (b = 2 → Central.alt g ≤ Central.image g ∧
      (Odd n → Central.image g = ⊤)) := by
  simp only [explicitThreshold,max_le_iff] at hn
  obtain ⟨hl,hF,hD',hJ,hk,hd,hm,hpre⟩ := hn
  have hr : UnramifiedAbove F n :=
    fun p hp hpn ↦ (ramificationBound_spec F).2 p hp (hF.trans_lt hpn)
  have hpre' (i : ℕ) (hi : i < J) : (u i).num.natAbs ≤ n ∧ (u i).den ≤ n :=
    max_le_iff.mp ((le_sup (f:=fun i ↦ max (u i).num.natAbs (u i).den)
      (mem_range.mpr hi)).trans hpre)
  obtain ⟨E,hE,hw⟩ := explicit_exclusions ha hb hD hu he hk₀
    (by unfold bound at hl; omega) hD' hJ hk hm hpre'
  have hc : E.card+2 ≤ n.sqrt :=
    (Nat.add_le_add_right hE 2).trans (Nat.le_sqrt'.mpr hd)
  have hu' := fun i (_ : i ≤ n) ↦ weights_ne ha hb hu i
  rw [← row_weights ha hb n]
  have hi := irreducible_of_card F ha hb hl hr hu' hc (fun p j _ ↦ hw p j)
  refine ⟨hi,?_⟩
  rintro rfl
  exact large_image_of_tests F (by unfold bound at hl; omega) hr hu' hi
    (half_tests_of_card ha hl hc) (fun p j _ ↦ hw p j)

/-- The author's general appendix maximum with the denominator set to
two. The additional half-integral reduction below 2^80 is not used. -/
theorem half_at_appendix_bound
    (ha : a.natAbs.Coprime 2) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a 2 A D J r u)
    (hk₀ : specialNumerator A a 2 ≠ 0)
    (hn : threshold F a 2 0 ≤ n)
    (hJ : 100*J ≤ n) (hD' : 100*D ≤ n)
    (hk : 100*(specialNumerator A a 2).natAbs ≤ n)
    (hd : 100*(A.natDegree+2)^2 ≤ n) (hm : 100*((A.natDegree+1)*height A) ≤ n)
    (hpre : 100*prefixHeight u J ≤ n) :
    let g := (∑ i ∈ range (n+1), monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨hl,hF⟩ := threshold_spec F (by decide : 2 ≤ 2) le_rfl hn
  have hF' := ramificationBound_le F (by unfold bound at hl; omega : 1 ≤ n) hF
  have hl' : bound a 2 0 ≤ n := by simpa using hl
  have hN : explicitThreshold F a 2 A D J u ≤ n := by
    unfold explicitThreshold bound
    unfold bound at hl'
    omega
  obtain ⟨hi,hg⟩ := at_explicitThreshold F ha (by decide) hD hu he hk₀ hN
  exact ⟨hi,hg rfl⟩

end TaylorGalois.Reciprocal.PolynomialWeights
