import TaylorGalois.CountFieldAsymptotic
import TaylorGalois.Frequency

/-!
# Positivity, vanishing and density for square-root counts

Finite modifications of the exceptional set affect the count by a
uniformly bounded term. The leading coefficient vanishes exactly for
finite exceptional sets. We use the paper's frequency convention for
the density result, i.e. we omit the first two degrees.
-/

open Finset Filter Topology TaylorGalois.Frequency Asymptotics
open scoped Classical
noncomputable section
namespace TaylorGalois.Binomial.CountField

variable {F : Type*} [Field F] [NumberField F]
  {a : ℤ} {b : ℕ} {k : ℕ × ℕ} {P Q : ℕ → Prop} {c : ℝ}

theorem count_period_zero_iff {m : ℕ} (hm : 0 < m) (h : ∀ v, P (v+m) ↔ P v) :
    count P m = 0 ↔ ∀ v, 0 < v → ¬ P v := by
  constructor
  · intro hz v hv hp
    have hu := count_mono P (Nat.mod_lt v hm).le
    have hc := count_periodic h v
    have hpos : 0 < count P v :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_Icc.mpr ⟨hv,le_rfl⟩,hp⟩⟩
    rw [hz, mul_zero] at hc
    omega
  · intro h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hi,hp⟩ := mem_filter.mp hv
    exact h v (mem_Icc.mp hi).1 hp

/-- Finite congruence criterion for vanishing. -/
theorem constant_zero_iff (hb : 0 < b) :
    constant F a b = 0 ↔
      ∀ k ∈ classes F a, ∀ v, 0 < v → ¬ congruence a b k v := by
  unfold constant term
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have he : 0 < k.2 := Nat.pos_of_ne_zero (mem_classes.mp hk).2.2.1.ne_zero
  rw [div_eq_zero_iff, or_iff_left (by positivity), Nat.cast_eq_zero,
    count_period_zero_iff (by positivity) (congruence_periodic a b k)]

/-- Positive numerators always supply a congruence solution. -/
theorem constant_pos (F : Type*) [Field F] [NumberField F] (ha : 0 < a) (hb : 0 < b) :
    0 < constant F a b := by
  obtain ⟨e,v,he,hv,h⟩ := factor_exists (m := a.toNat) (by omega)
  have h' : a = (e:ℤ)*(v:ℤ)^2 := by
    rw [← Int.toNat_of_nonneg ha.le,h]
    push_cast
    rfl
  have hk : (0,e) ∈ classes F a := by
    refine mem_classes.mpr ⟨ha.ne', by simp, he, (e:F)*v, ?_⟩
    rw [h']
    push_cast
    ring
  apply lt_of_le_of_ne (constant_nonneg F a b)
  intro hz
  apply (constant_zero_iff hb).mp hz.symm (0,e) hk v hv
  simp [congruence,h']

theorem count_bound_of_imp {N : ℕ} (h : ∀ n ≥ N, P n → Q n) (X : ℕ) :
    count P X ≤ count Q X + N := by
  have hs : (Icc 1 X).filter P ⊆ (Icc 1 X).filter Q ∪ range N := by
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    rcases lt_or_ge n N with ht | ht
    · exact mem_union_right _ (mem_range.mpr ht)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h n ht hp⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by rw [card_range]; rfl))

theorem SqrtCount.congr (h : SqrtCount P c) (he : ∀ᶠ n in atTop, P n ↔ Q n) :
    SqrtCount Q c := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N + C, fun X => ?_⟩
  refine (abs_sub_le _ (count P X : ℝ) _).trans (add_le_add ?_ (hC X))
  have h1 : (count Q X : ℝ) ≤ count P X + (N:ℝ) := by
    exact_mod_cast count_bound_of_imp (fun n hn => (hN n hn).mpr) X
  have h2 : (count P X : ℝ) ≤ count Q X + (N:ℝ) := by
    exact_mod_cast count_bound_of_imp (fun n hn => (hN n hn).mp) X
  rw [abs_le]
  constructor <;> linarith

theorem SqrtCount.isBigO (h : SqrtCount P c) :
    (fun X : ℕ => (count P X : ℝ) - c*√X) =O[atTop] (fun _ => (1:ℝ)) := by
  obtain ⟨C,hC⟩ := h
  refine IsBigO.of_bound C (Eventually.of_forall fun X => ?_)
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using hC X

theorem SqrtCount.isBigO_real (h : SqrtCount P c) :
    (fun X : ℝ => (count P ⌊X⌋₊ : ℝ) - c*√X) =O[atTop] (fun _ => (1:ℝ)) := by
  obtain ⟨C,hC⟩ := h
  refine IsBigO.of_bound (C+|c|) ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  refine (abs_sub_le _ (c*√⌊X⌋₊) _).trans (add_le_add (hC _) ?_)
  rw [← mul_sub, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt (Nat.floor_le hX)))]
  nlinarith [Real.sq_sqrt hX, Real.sq_sqrt (show 0 ≤ (⌊X⌋₊:ℝ) by positivity),
    Real.sqrt_nonneg (⌊X⌋₊:ℝ), Real.sqrt_nonneg X, Nat.lt_floor_add_one X]

private theorem sqrt_atTop : Tendsto (fun n : ℕ => √n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem SqrtCount.zero_iff (h : SqrtCount P c) (hc : 0 ≤ c) :
    c = 0 ↔ ∀ᶠ n in atTop, ¬ P n := by
  obtain ⟨C,hC⟩ := h
  constructor
  · intro hz
    have hb : BddAbove (Set.range (count P)) := by
      refine ⟨⌊C⌋₊, ?_⟩
      rintro _ ⟨n,rfl⟩
      exact Nat.le_floor (by simpa [hz] using hC n)
    obtain ⟨N,hN⟩ := Nat.sSup_mem (Set.range_nonempty (count P)) hb
    filter_upwards [eventually_gt_atTop N] with n hn hp
    have hlt : count P N < count P n := by
      apply card_lt_card
      refine (ssubset_iff_of_subset (filter_subset_filter _ (Icc_subset_Icc_right hn.le))).mpr ?_
      exact ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,hp⟩, by simp [hn.not_ge]⟩
    exact hlt.not_ge (hN.symm ▸ le_csSup hb (Set.mem_range_self n))
  · intro he
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    by_contra hne
    have hp : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
    obtain ⟨X,hX⟩ := ((sqrt_atTop.const_mul_atTop hp).eventually
      (eventually_gt_atTop ((N:ℝ)+C))).exists
    have hu : count P X ≤ N := by
      have hg := count_bound_of_imp (Q := fun _ => False) hN X
      simpa [count] using hg
    have hX' : (N:ℝ)+C < c*√X := hX
    linarith [(abs_le.mp (hC X)).1, (Nat.cast_le (α := ℝ)).mpr hu]

theorem SqrtCount.density_zero (h : SqrtCount P c) :
    Tendsto (fun n : ℕ => count P n / (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h
  have ht : Tendsto (fun n : ℕ => C/(n:ℝ) + c/√n) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := C)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ) : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
    have h2 := (tendsto_const_nhds (x := c)).div_atTop sqrt_atTop
    simpa only [zero_add] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hu : (count P n : ℝ) ≤ C+c*√n := sub_le_iff_le_add.mp (abs_le.mp (hC n)).2
  refine (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ))).trans_eq ?_
  rw [add_div]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

theorem SqrtCount.freq_zero (h : SqrtCount P c) :
    Tendsto (freq {n | P n}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.density_zero
    (Eventually.of_forall fun n => by rw [freq_eq_card]; positivity) ?_
  apply Eventually.of_forall
  intro n
  rw [freq_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (Icc_subset_Icc_left (by decide : 1 ≤ 3))))

theorem SqrtCount.freq_one (h : SqrtCount P c) :
    Tendsto (freq {n | ¬P n}) atTop (𝓝 1) := by
  let d := digit ({n | P n} ∩ Set.Ici 3)
  have ht : Tendsto (fun n => 1 - mean d n) atTop (𝓝 1) := by
    simpa only [sub_zero, d, freq] using (tendsto_const_nhds (x := (1:ℝ))).sub h.freq_zero
  have he : digit ({n | ¬P n} ∩ Set.Ici 3) =ᶠ[atTop] (fun j => 1 - d j) := by
    filter_upwards [eventually_ge_atTop 2] with j hj
    by_cases h : P (j+1) <;> simp [d, digit, h, show 3 ≤ j+1 by omega]
  refine tendsto_of_error (tendsto_mean_sub_of_eventuallyEq he) (ht.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mean_sub (fun _ => 1) d, mean_const _ hn]

theorem sqrtCount_false : SqrtCount (fun _ => False) 0 := by
  exact ⟨0, fun X => by simp [count]⟩

/-- A criterion for the full triple, allowing finitely many other groups. -/
theorem SqrtCount.triple {S A O : Set ℕ} (h : SqrtCount P c)
    (hs : ∀ᶠ n in atTop, n ∈ S ↔ ¬ P n) (ha : ∀ᶠ n in atTop, P n ↔ n ∈ A)
    (ho : ∀ᶠ n in atTop, n ∉ O) :
    Tendsto (Frequency.triple S A O) atTop (𝓝 (1,0,0)) := by
  have h1 : Tendsto (freq S) atTop (𝓝 1) :=
    tendsto_of_error (tendsto_freq_sub_of_eventuallyEq hs) h.freq_one
  have h2 : Tendsto (freq A) atTop (𝓝 0) := (h.congr ha).freq_zero
  have h3 : Tendsto (freq O) atTop (𝓝 0) := by
    refine (sqrtCount_false.congr (Q := fun n => n ∈ O) ?_).freq_zero
    filter_upwards [ho] with n hn
    simp [hn]
  exact h1.prodMk_nhds (h2.prodMk_nhds h3)

end TaylorGalois.Binomial.CountField
