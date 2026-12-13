import TaylorGalois.SieveSharpMain
import TaylorGalois.ExtremalAttainment

/-!
# Negligibility of degrees escaping all bounded square classes

The class count up to J² log⁶(n) is eventually bounded independently
of J. On larger classes the cubic amplification saves the remaining
three powers of the logarithm by counting positive roots. Thus if
all surviving squarefree parts exceed J², the leading coefficient
is O(1/J). The initial range can depend on J.
-/

namespace TaylorGalois.Sieve
open Finset Filter Topology Reciprocal
open scoped Classical

variable {a δ : ℤ} {T : Finset ℤ} {b B K J : ℕ}

/-- The class and its positive root for a fixed twist and a common prime set. -/
def LargeTests (a δ : ℤ) (b J : ℕ) (P : Finset ℕ) (m : ℕ) : Prop :=
  ∃ (d : ℤ) (t : ℕ), Squarefree d ∧ 0 < t ∧
    δ * discSign m * a * (a + b * (m:ℤ)) = d * (t:ℤ)^2 ∧ J^2 < d.natAbs ∧
    ∀ p ∈ P, chi d p = 1

/-- For a saving J it suffices to exclude classes up to ((log₂ n + 1)³ J)².
If only the smaller classes up to J² can be excluded, use the uniform
bound on the number of classes between the two cutoffs. -/
private def ClassCondition (B K n J L : ℕ) : Prop :=
  (Nat.log 2 n+1)^3 * J ≤ L ∨
    (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ J^2*(Nat.log 2 n+1)^6) →
      (∀ d ∈ D, ∀ p ∈ P, chi d p = 1) → D.card ≤ 256*K*B)

private theorem large_tests_bound (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (B K : ℕ) :
    ∃ c : ℕ, ∀ f g : ℕ → ℕ, (∀ n, 0 < f n) → (∀ n, f n ≤ g n) →
      (∀ᶠ n : ℕ in atTop, ClassCondition B K n (f n) (g n)) →
      ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) → n ≤ K*(Nat.log 2 n+1)*P.card →
      ∀ S : Finset ℕ, (∀ m ∈ S, m ≤ 2*n) →
        (∀ m ∈ S, ∃ δ ∈ T, LargeTests a δ b (g n) P m) → S.card * f n ≤ c*n.sqrt := by
  let c := (256*K*B + 12*((B+1)*K)^3) * (4*(height T a b+1))
  refine ⟨T.card*c,fun f g hf hfg hclasses => ?_⟩
  filter_upwards [hclasses, eventually_cube (height T a b) K,
    eventually_gt_atTop 0] with n hw hg hn
  let J := f n
  intro P hp hk S hS hloc
  let R (δ : ℤ) := S.filter (LargeTests a δ b (g n) P)
  have hu : S ⊆ T.biUnion R := by
    intro m hm
    obtain ⟨δ,hδ,hδ'⟩ := hloc m hm
    exact mem_biUnion.mpr ⟨δ,hδ,mem_filter.mpr ⟨hm,hδ'⟩⟩
  have hbound (δ : ℤ) (hδ : δ ∈ T) : (R δ).card*J ≤ c*n.sqrt := by
    have hg' (m : ℕ) (hm : m ∈ R δ) : LargeTests a δ b (g n) P m := (mem_filter.mp hm).2
    unfold LargeTests at hg'
    choose! d t hsf ht he hl htest using hg'
    have hsize (m : ℕ) (hm : m ∈ R δ) :
        (d m).natAbs * (t m)^2 ≤ height T a b*n := by
      have h := numerator_le hδ hn (hS m (mem_filter.mp hm).1) (a := a) (b := b)
      rwa [he m hm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    have hcard : ∀ U ⊆ R δ, ∀ r : ℕ, (∀ m ∈ U, t m ≤ r) →
        U.card ≤ (U.image d).card * (2*r) :=
      fun _ hu' _ hr => card_of_bounded_roots (hT δ hδ) ha hb
        (fun m hm => ht m (hu' hm)) hr (fun m hm => he m (hu' hm))
    have hp' : ∀ p ∈ P, p.Prime ∧ p ≤ B*n := fun p h => ⟨(hp p h).1,(hp p h).2.2⟩
    unfold c
    rw [mul_assoc]
    rcases hw with hL|hsmall
    · refine (large_class_count (J := J) hn hp' hk (hg P.card hk) hsf ht hsize ?_ htest
        (hcard _ (Subset.refl _))).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      exact fun m hm => (Nat.pow_le_pow_left hL 2).trans (hl m hm).le
    · exact sharp_class_count_scaled (hf n) hn hp' hk (hg P.card hk) (hsmall P hp hk)
        hsf ht hsize (fun m hm => (Nat.pow_le_pow_left (hfg n) 2).trans (hl m hm).le) htest hcard
  calc
    _ ≤ (∑ δ ∈ T, (R δ).card) * J := Nat.mul_le_mul_right _
      ((card_le_card hu).trans card_biUnion_le)
    _ = ∑ δ ∈ T, (R δ).card * J := sum_mul _ _ _
    _ ≤ ∑ _ ∈ T, c*n.sqrt := sum_le_sum hbound
    _ = _ := by
      rw [sum_const, smul_eq_mul]
      exact (mul_assoc T.card c n.sqrt).symm

variable {C : ℝ} {Bad : (ℕ → ℕ → ℚ) → ℕ → Prop}

/-- Once a bound on the absolute squarefree part is fixed, it fails
uniformly at all sufficiently large bad degrees. -/
def Escapes (T : Finset ℤ) (a : ℤ) (b : ℕ) (C : ℝ)
    (Bad : (ℕ → ℕ → ℚ) → ℕ → Prop) : Prop :=
  ∀ R : ℕ, ∀ᶠ m : ℕ in atTop, ∀ u, Admissible C u → Bad u m →
    ∃ δ ∈ T, ∃ (d : ℤ) (t : ℕ), Squarefree d ∧ 0 < t ∧
      δ * discSign m * a * (a + b * (m:ℤ)) = d * (t:ℤ)^2 ∧ R < d.natAbs ∧
      ∀ p j : ℕ, (m:ℝ) + C < p → Witness a b m p j → Odd j → chi d p = 1

/-- At degree m, all bad rows admit a class of size strictly above g(m)². -/
def EscapesAt (T : Finset ℤ) (a : ℤ) (b : ℕ) (C : ℝ)
    (Bad : (ℕ → ℕ → ℚ) → ℕ → Prop) (g : ℕ → ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ u, Admissible C u → Bad u m →
    ∃ δ ∈ T, ∃ (d : ℤ) (t : ℕ), Squarefree d ∧ 0 < t ∧
      δ * discSign m * a * (a + b * (m:ℤ)) = d * (t:ℤ)^2 ∧ (g m)^2 < d.natAbs ∧
      ∀ p j : ℕ, (m:ℝ) + C < p → Witness a b m p j → Odd j → chi d p = 1

private theorem escape_windows_all (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : OddSupply a b ⌊C⌋₊) :
    ∃ c : ℕ, ∀ f g : ℕ → ℕ, (∀ n, 0 < f n) → (∀ n, f n ≤ g n) → Monotone g →
      (∀ᶠ n : ℕ in atTop, ClassCondition (b+1) 2048 n (f n) (g n)) → EscapesAt T a b C Bad g →
      ∀ᶠ n : ℕ in atTop, ∀ u, Admissible C u →
      ((Icc n (n+n/200)).filter (Bad u)).card * f n ≤ c * n.sqrt := by
  obtain ⟨c,hw⟩ := large_tests_bound hT ha hb (b+1) 2048
  refine ⟨c,fun f g hf hfg hmg hclasses hesc => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hesc
  filter_upwards [hw f g hf hfg hclasses, hs, eventually_ge_atTop a.natAbs, eventually_ge_atTop (b+1),
    eventually_ge_atTop N] with n hwin hs' ha' hb' hn
  obtain ⟨P,hl,hp⟩ := hs'
  have hp' : ∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ (b+1)*n := by
    intro p h
    obtain ⟨j,w,-⟩ := (hp _ h).2
    exact ⟨w.prime,w.large,w.size ha'⟩
  intro u hu
  apply hwin P hp' (count_of_prime_product hb' hl fun p h => (hp' _ h).2.2)
  · intro m hm
    have := (mem_Icc.mp (mem_filter.mp hm).1).2
    omega
  · intro m hm
    obtain ⟨hm,hbad⟩ := mem_filter.mp hm
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    obtain ⟨δ,hδ,d,t,hsf,ht,he,habs,hpval⟩ := hN m (hn.trans hm₁) u hu hbad
    refine ⟨δ,hδ,d,t,hsf,ht,he,(Nat.pow_le_pow_left (hmg hm₁) 2).trans_lt habs,?_⟩
    intro p h
    obtain ⟨hd,j,w,hj⟩ := hp p h
    have hf : (m:ℝ) + ⌊C⌋₊ + 1 ≤ p := by
      exact_mod_cast (show m + ⌊C⌋₊ + 1 ≤ p by omega)
    exact hpval p j (by linarith [Nat.lt_floor_add_one C]) (w.extend hm₁ (by omega)) hj

/-- A growing lower bound for the squarefree parts yields a quantitative
saving. This estimate only requires the cubic amplification. -/
theorem escape_windows_variable (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : OddSupply a b ⌊C⌋₊) (f : ℕ → ℕ) (hf : Monotone f) (hf' : ∀ n, 0 < f n)
    (hesc : EscapesAt T a b C Bad (fun n => (Nat.log 2 n+1)^3 * f n)) :
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ u, Admissible C u →
      ((Icc n (n+n/200)).filter (Bad u)).card * f n ≤ c * n.sqrt := by
  obtain ⟨c,hc⟩ := escape_windows_all (Bad := Bad) hT ha hb hs
  refine ⟨c,hc f (fun n => (Nat.log 2 n+1)^3*f n) hf' ?_ ?_
    (Eventually.of_forall fun _ => Or.inl le_rfl) hesc⟩
  · exact fun n => Nat.le_mul_of_pos_left _ (by positivity)
  · exact fun _ _ h => Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) 3) (hf h)

/-- The arbitrary saving J in the leading coefficient is uniform over all
the coefficients. The onset of the estimate may depend on J. -/
theorem escape_windows (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : OddSupply a b ⌊C⌋₊) (hesc : Escapes T a b C Bad) :
    ∃ c : ℕ, ∀ J : ℕ, 0 < J → ∀ᶠ n : ℕ in atTop, ∀ u, Admissible C u →
      ((Icc n (n+n/200)).filter (Bad u)).card * J ≤ c * n.sqrt := by
  obtain ⟨c,hc⟩ := escape_windows_all (Bad := Bad) hT ha hb hs
  refine ⟨c,fun J hJ => hc (fun _ => J) (fun _ => J) (fun _ => hJ) (fun _ => le_rfl)
    monotone_const ?_ (hesc (J^2))⟩
  exact (small_classes_scaled (b+1) 2048 (J^2)).mono fun _ h => Or.inr h

open Binomial.CountField

/-- A single leading numerator, independent of J. Only the additive
constant may grow when J is increased. -/
theorem escape_global (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : OddSupply a b ⌊C⌋₊) (hesc : Escapes T a b C Bad) :
    ∃ c : ℕ, ∀ J : ℕ, 0 < J → ∃ D : ℕ, ∀ u, Admissible C u → ∀ X : ℕ,
      count (Bad u) X * J ≤ D + c * X.sqrt := by
  obtain ⟨c,hw⟩ := escape_windows hT ha hb hs hesc
  refine ⟨6*200*c,fun J hJ => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hw J hJ)
  refine ⟨4*N*J,fun u hu X => ?_⟩
  have h : ∀ n ≥ N, ((Icc n (n+n/200)).filter (Bad u)).card * J ≤ c * 1 * n.sqrt :=
    fun n hn => by simpa only [mul_one] using hN n hn u hu
  simpa only [count,mul_one] using
    (global_scaled_bound (w := fun _ => 1) (by decide) monotone_const h X)


/-- Little-o comparison at real cutoffs, uniform over all admissible arrays. -/
theorem escape_rate_uniform (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : OddSupply a b ⌊C⌋₊) (hesc : Escapes T a b C Bad) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ u, Admissible C u →
      Extremal.rate (Bad u) x < ε := by
  obtain ⟨c,hc⟩ := escape_global hT ha hb hs hesc
  intro ε he
  obtain ⟨J,hJ⟩ := exists_nat_gt (((c:ℝ)+1)/ε)
  have hj : 0 < J := by exact_mod_cast (lt_trans (by positivity) hJ : (0:ℝ) < J)
  have heJ : (c:ℝ)+1 < ε * J := by
    rw [mul_comm ε]
    exact (div_lt_iff₀ he).mp hJ
  obtain ⟨D,hD⟩ := hc J hj
  filter_upwards [eventually_ge_atTop ((D:ℝ)^2),eventually_gt_atTop 0] with x hd hx
  intro u hu
  have hD' := Real.le_sqrt_of_sq_le hd
  have hsqrt : (↑⌊x⌋₊.sqrt : ℝ) ≤ √x :=
    Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' ⌊x⌋₊) (Nat.floor_le hx.le))
  have hr : (count (Bad u) ⌊x⌋₊ : ℝ)*J ≤ (D:ℝ)+c*(↑⌊x⌋₊.sqrt:ℝ) := by
    exact_mod_cast hD u hu ⌊x⌋₊
  rw [Extremal.rate,div_lt_iff₀ (Real.sqrt_pos.mpr hx)]
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg J : (0:ℝ) ≤ J)
  calc
    _ ≤ _ := hr
    _ ≤ √x + c * √x := add_le_add hD' (mul_le_mul_of_nonneg_left hsqrt (by positivity))
    _ = ((c:ℝ)+1)*√x := by ring
    _ < (ε*J)*√x := mul_lt_mul_of_pos_right heJ (Real.sqrt_pos.mpr hx)
    _ = _ := by ring

theorem rate_of_uniform
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ u, Admissible C u →
      Extremal.rate (Bad u) x < ε)
    (u : ℕ → ℕ → ℚ) (hu : Admissible C u) :
    Tendsto (Extremal.rate (Bad u)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ hb' => Eventually.of_forall fun _ =>
      hb'.trans_le (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)), ?_⟩
  exact fun ε he => (h ε he).mono fun _ hx => hx u hu

end TaylorGalois.Sieve
