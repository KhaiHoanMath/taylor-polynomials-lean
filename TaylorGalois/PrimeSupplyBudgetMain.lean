import TaylorGalois.PrimeSupplyBudget

/-!
# Fixed fractional prime losses in the group theorem and the sieve

The numerical two-cycle tests only need a fixed positive fraction of
the logarithmic weight. The discriminant sieve has a separate, explicit
allowance. Taking the smaller of the two allowances gives one constant
for all fields, fixed margins and multiplier arrays.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Sieve Finset Filter Central
open scoped Classical Topology

variable {a : ℤ} {b c n K : ℕ} {v : ℕ → ℕ → ℚ}

/-- A sufficient allowance for all three arguments. K is an inverse
measure of the loss, so a larger K always allows fewer exclusions. -/
structure ValidBudget (a : ℤ) (b K : ℕ) : Prop where
  irreducibility : 32 ≤ K
  sieve : 4*2048*allowance (b+1) 2048 ≤ K
  tests : ∀ᶠ n : ℕ in atTop, ∀ E : Finset ℕ, (∀ p ∈ E, p.Prime) →
    (∏ p ∈ E,p) ≤ 2^(n/K) →
      Inertia.Tests (fun j ↦ ∃ p, Witness a b n p j ∧ n+0 < p ∧ p ∉ E) n

theorem exists_validBudget (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∃ K : ℕ, ValidBudget a b K := by
  obtain ⟨δ,hd,ht⟩ := eventually_tests h hb 0
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.log 2 / δ)
  let K := max L (max 32 (4*2048*allowance (b+1) 2048))
  refine ⟨K,le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),?_⟩
  have hK : Real.log 2 / δ < K :=
    hL.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  filter_upwards [ht] with n hT E hE hl
  apply hT E hE
  have hm : (∏ p ∈ E, (p:ℝ)) ≤ 2^(n/K) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hl
  have hp : 0 < ∏ p ∈ E, (p:ℝ) := prod_pos fun p h ↦ Nat.cast_pos.mpr (hE p h).pos
  refine (Real.log_le_log hp hm).trans ?_
  rw [Real.log_pow]
  have h₁ := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp hK).le
    (Nat.cast_nonneg (α:=ℝ) (n/K))
  have h₂ : ((n/K:ℕ):ℝ) * K ≤ n := by exact_mod_cast Nat.div_mul_le_self n K
  linarith [mul_le_mul_of_nonneg_left h₂ hd.le]

variable (F : Type*) [Field F] [NumberField F]

/-- A single starting degree works for every row satisfying the fixed
product allowance at that degree. -/
theorem ValidBudget.rows (hk : ValidBudget a b K)
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ → ℚ, (∀ i ≤ n, u i ≠ 0) → LossAt a b 0 K n u →
      let f := (row a b n u).map (Rat.castHom F)
      Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  filter_upwards [hk.tests,eventually_ge_atTop (bound a b 0),eventually_unramifiedAbove F]
    with n ht hn hF u hu hr
  obtain ⟨E,hE,hl,hw⟩ := hr
  have hp (p) (hm : p ∈ E) := (hE p hm).1
  have hs : (∅ : Finset ℕ).card + 3 ≤ n.sqrt := by
    rw [card_empty]
    apply Nat.le_sqrt.mpr
    unfold bound at hn
    omega
  have hl' := hl.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_le_div_left hk.irreducibility (by decide)))
  have hi := row_irreducible_of_good_weights F h hb hn hF hu hp hl' hs
    (fun p j hp he _ ↦ hw p j hp he)
  exact ⟨hi,large_image_of_tests F (by unfold bound at hn; omega) hF hu hi (ht E hp hl) hw⟩


/-- Uniformity on short intervals. Both the lower endpoint threshold
and the implied constant precede the choice of rows. -/
theorem ValidBudget.windows (hk : ValidBudget a b K)
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ v : ℕ → ℕ → ℚ,
      (∀ m ∈ Icc n (n+n/200), (∀ i ≤ m, v m i ≠ 0) ∧ LossAt a b 0 K m (v m)) →
      ((Icc n (n+n/200)).filter fun m ↦ image (sectionRow F a b v m) ≠ ⊤).card ≤
        D*n.sqrt := by
  have hT : ∀ δ ∈ twists F, δ ≠ 0 := fun _ hδ ↦ (mem_twists.mp hδ).1.ne_zero
  have ha : a ≠ 0 := fun hz ↦ nonintegral h hb (hz.symm ▸ dvd_zero _)
  let H := allowance (b+1) 2048
  have hH : 0 < H := by unfold H allowance; omega
  obtain ⟨D,hD⟩ := robust_windows hT ha (by omega : b ≠ 0) (b+1) 2048
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hk.rows F h hb)
  refine ⟨D,?_⟩
  filter_upwards [hD,odd_supply h hb 0,eventually_ge_atTop a.natAbs,eventually_ge_atTop (b+1),
    eventually_ge_atTop N,eventually_ge_atTop ((twists F).sup Int.natAbs)]
    with n hwin hs ha' hb' hn hT' v hv
  obtain ⟨P,hl,hp⟩ := hs
  have hp' : ∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ (b+1)*n := by
    intro p h'
    obtain ⟨j,w,-⟩ := (hp _ h').2
    exact ⟨w.prime,w.large,w.size ha'⟩
  have hc := count_of_prime_product hb' hl fun p h' ↦ (hp' _ h').2.2
  apply hwin P hp' hc
  · intro m hm
    have := (mem_Icc.mp (mem_filter.mp hm).1).2
    omega
  intro m hm
  obtain ⟨hmem,hx⟩ := mem_filter.mp hm
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hmem
  obtain ⟨hu,hr⟩ := hv m hmem
  obtain ⟨hi,hg,ho⟩ := hN m (hn.trans h₁) (v m) hu hr
  obtain ⟨E,hE,hprod,hw⟩ := hr.mono (by positivity : 0 < 4*2048*H) hk.sieve
  have he := (Nat.even_or_odd m).resolve_right (fun h' ↦ hx (ho h'))
  obtain ⟨δ,hδ,hsq⟩ := discriminant_twist hi hg hx
  have hz : a + b*(m:ℤ) ≠ 0 := fun h' ↦ nonintegral h hb ⟨-(m:ℤ),by linarith⟩
  have hsign : discSign m ≠ 0 := Int.natAbs_ne_zero.mp (by rw [discSign_abs]; decide)
  obtain ⟨d,t,hd,ht,hf⟩ := signed_factor
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hT δ hδ) hsign) ha) hz)
  refine ⟨δ,hδ,d,t,hd,ht,hf,E,rare_size (by omega : 2 ≤ n) (by omega : m ≤ 2*n)
    (by decide) hH hc (fun _ h' ↦ h₁.trans_lt (hE _ h').2) hprod,?_⟩
  intro p hp₁ hp₂
  obtain ⟨hd',j,w,hj⟩ := hp p hp₁
  have w' := w.extend h₁ (by omega : m < p)
  have hδ' : ¬(p:ℤ) ∣ δ := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (hT δ hδ))
      ((le_sup hδ).trans_lt (hT'.trans_lt w.large))
  exact w'.weighted_symbol (by omega) hu (hw p j (by omega) hp₂ w') hj he hδ' hsq hf


/-- A single loss parameter suffices for all but finitely many rows.
The finitely many earlier rows may be arbitrary. -/
theorem ValidBudget.conclusions (hk : ValidBudget a b K) (h : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hv : ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, v n i ≠ 0)
    (hr : SmallLoss a b 0 K v) :
    LargeWithCount F (sectionRow F a b v) := by
  have hg : ∀ᶠ n : ℕ in atTop, let f := sectionRow F a b v n
      Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
    filter_upwards [hk.rows F h hb,hv,hr] with n hG hu hR
    exact hG _ hu hR
  obtain ⟨D,hD⟩ := hk.windows F h hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.and hr)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hD.and (eventually_ge_atTop N))
  have hW (n : ℕ) (hn : M ≤ n) :
      ((Icc n (n+n/200)).filter fun m ↦ image (sectionRow F a b v m) ≠ ⊤).card ≤
        D*n.sqrt := by
    obtain ⟨h',hn'⟩ := hM n hn
    exact h' v (fun m hm ↦ hN m (hn'.trans (mem_Icc.mp hm).1))
  refine ⟨hg,?_,?_⟩
  · let A := globalConst M D 200
    refine ⟨(A : ℝ)+1,by positivity,fun X hx ↦ ?_⟩
    have hX := Nat.cast_le (α:=ℝ) |>.mpr (global_sqrt_bound (by decide) hW ⌊X⌋₊)
    rw [Nat.cast_mul] at hX
    refine hX.trans (mul_le_mul (by unfold A; linarith) ?_ (by positivity) (by positivity))
    apply Real.le_sqrt_of_sq_le
    exact le_trans (by exact_mod_cast Nat.sqrt_le' ⌊X⌋₊) (Nat.floor_le hx)
  · refine Sieve.triple_of_windows (N:=M) (c:=D) (by decide : 0 < 200) ?_ ?_
    · intro n hn
      exact (hW n hn).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))
    · filter_upwards [hg,hv,hr,hk.tests,eventually_ge_atTop 2] with n hG hu hR hT hn
      obtain ⟨E,hE,hp,_⟩ := hR
      obtain ⟨j,_,_,_,p,w,_⟩ := (hT E (fun p h ↦ (hE p h).1) hp).short
      refine ⟨hG.1.separable,?_⟩
      rw [sectionRow,Polynomial.natDegree_map,w.degree hu]
      exact hn

universe u

/-- Uniform fixed loss, with the loss parameter chosen before the field,
the margin c and the array. -/
def ExistsSmallLoss (a : ℤ) (b : ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (F : Type u) [Field F] [NumberField F] (c : ℕ) (v : ℕ → ℕ → ℚ),
    (∀ᶠ n : ℕ in atTop, ∀ i ≤ n, v n i ≠ 0) →
    SmallLoss a b c K v → LargeWithCount F (sectionRow F a b v)

/-- A product of size 2^(n/K), for one fixed K depending on a and b,
can be lost throughout the two-cycle argument and the sieve. -/
theorem exists_small_loss (h : a.natAbs.Coprime b) (hb : 2 ≤ b) : ExistsSmallLoss.{u} a b := by
  obtain ⟨K,hk⟩ := exists_validBudget h hb
  have hK : 0 < K := lt_of_lt_of_le (by decide) hk.irreducibility
  refine ⟨8*K,by positivity,?_⟩
  intro F _ _ c v hv hr
  exact hk.conclusions F h hb hv (hr.without_margin hK)

/-- The same conclusion with at most εn / log n failed witness primes,
for one fixed positive ε independent of the field and the array. -/
theorem exists_fractional_loss (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (F : Type u) [Field F] [NumberField F] (c : ℕ) (v : ℕ → ℕ → ℚ),
      (∀ᶠ n : ℕ in atTop, ∀ i ≤ n, v n i ≠ 0) →
      FewFailures a b c ε v → LargeWithCount F (sectionRow F a b v) := by
  obtain ⟨K,hk⟩ := exists_validBudget h hb
  have hK : 0 < K := lt_of_lt_of_le (by decide) hk.irreducibility
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / ((8*K:ℕ):ℝ),by positivity,?_⟩
  intro F _ _ c v hv hf
  exact hk.conclusions F h hb hv (hf.smallLoss hK)

end TaylorGalois.Reciprocal
