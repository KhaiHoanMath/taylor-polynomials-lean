import TaylorGalois.ExtremalField

/-!
# Escape of the excess from bounded square classes

The prime input is qualitative and concerns only fixed arithmetic
progressions. For every fixed bound on the square class we obtain a
uniform threshold, independent of the entire admissible array.
-/

namespace TaylorGalois.Extremal
open Filter Sieve Reciprocal

/-- Primes in a fixed relative subinterval of the available window. -/
def NearbyPrimes : Prop :=
  ∀ m r b : ℕ, 0 < m → r.Coprime m → 2 ≤ b →
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ≡ r [MOD m] ∧
      (4*b+1)*n < 4*b*p ∧ 2*b*p < (2*b+1)*n

/-- A simultaneous supply of primes up to a given modulus. -/
def PrimeWindow (b : ℕ) (C : ℝ) (n M : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ M → ∀ x : ℕ, x.Coprime m →
    ∃ p : ℕ, p.Prime ∧ p ≡ x [MOD m] ∧ (n:ℝ) + C < p ∧ 2*b*p < (2*b+1)*n

variable {a : ℤ} {b : ℕ} {C : ℝ}

theorem eventually_primes (hp : NearbyPrimes) (hb : 2 ≤ b) (C : ℝ) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, PrimeWindow b C n M := by
  have hw : ∀ᶠ n : ℕ in atTop, ∀ i j : Fin (M+1),
      0 < i.val → j.val.Coprime i.val →
      ∃ p : ℕ, p.Prime ∧ p ≡ j.val [MOD i.val] ∧
        (4*b+1)*n < 4*b*p ∧ 2*b*p < (2*b+1)*n := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : 0 < i.val ∧ j.val.Coprime i.val
    · filter_upwards [hp _ _ _ h.1 h.2 hb] with n hx using fun _ _ => hx
    · exact Eventually.of_forall fun _ h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)
  filter_upwards [hw, tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((4*b:ℝ)*C))] with n hn hn'
  intro m hm hm' x hx
  have hr : x % m < m := Nat.mod_lt _ hm
  obtain ⟨p,hp,he,hl,hu⟩ := hn ⟨m,by omega⟩ ⟨x%m,by omega⟩ hm
    ((ZMod.coprime_mod_iff_coprime _ _).mpr hx)
  refine ⟨p,hp,he.trans (show x % m ≡ x [MOD m] from Nat.mod_mod _ _),?_,hu⟩
  have hl' : (4*(b:ℝ)+1)*n < 4*b*(p:ℝ) := by exact_mod_cast hl
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*(b:ℝ))
  linarith

theorem complete_of_primes (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C)
    {R n : ℕ} (hn : 2*a.natAbs < n) (hn' : b ≤ n)
    (hp : PrimeWindow b C n (modulus a b * (4*R))) {d : ℤ}
    (hd : Squarefree d) (hr : d.natAbs ≤ R)
    (ht : ∀ p j : ℕ, (n:ℝ) + C < p → Witness a b n p j → Odd j → chi d p = 1) :
    CompleteTest (modulus a b) (representative a b) d := by
  intro u hu hu' _ x hx he
  obtain ⟨p,hp',hpx,hl,hub⟩ := hp _ (period_pos (modulus_ge ha hb) hd)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)) x hx
  have hnp : n < p := by exact_mod_cast (show (n:ℝ) < p by linarith)
  obtain ⟨j,w,hj⟩ := witness_of_residue hb hn hn' hu hu' hp' hnp hub
    (((hpx.of_dvd (dvd_mul_right _ _)).mul_left u).trans he)
  rw [← chi_congr (d := d) (hpx.of_dvd (dvd_mul_left _ _))]
  exact ht p j hl w hj


/-- Quantitative version for *any* bound on the modulus up to which
a uniform supply of primes has already been established. -/
theorem escape (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    (he : ComparisonField F E a b) (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hC : 0 ≤ C) {R n : ℕ} (hn : 2*a.natAbs < n) (hn' : b ≤ n)
    (hp : PrimeWindow b C n (modulus a b * (4*R)))
    (hF : PrimeSupply.threshold F a b C ≤ n) (hE : PrimeSupply.threshold E a b 0 ≤ n)
    (hT : (twists F).sup Int.natAbs ≤ n)
    (u : ℕ → ℕ → ℚ) (hu : Admissible C u) (hex : excess F E a b u n) :
    ∃ δ ∈ twists F, ∃ d : ℤ, ∃ t : ℕ, Squarefree d ∧ 0 < t ∧
      δ * discSign n * a * (a + b*(n:ℤ)) = d * (t:ℤ)^2 ∧ R < d.natAbs ∧
      ∀ p j : ℕ, (n:ℝ) + C < p → Witness a b n p j → Odd j → chi d p = 1 := by
  have h2 := hb.trans hn'
  obtain ⟨hi,hg,ho⟩ := Reciprocal.classification F ha hb hC u hu n hF
  have heven := (Nat.even_or_odd n).resolve_right fun h => hex.1 (ho h)
  obtain ⟨δ,hδ,hsq⟩ := discriminant_twist (g := row a b n (u n)) hi hg hex.1
  have ha0 : a ≠ 0 := fun h => PrimeSupply.nonintegral ha hb (by simp [h])
  have hlin : a + b*(n:ℤ) ≠ 0 := by
    intro hz
    apply PrimeSupply.nonintegral ha hb
    exact ⟨-(n:ℤ), by linarith⟩
  have hδ0 := (mem_twists.mp hδ).1.ne_zero
  have hne : δ * numerator a b n ≠ 0 :=
    mul_ne_zero hδ0 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) ha0) hlin)
  obtain ⟨d,t,hd,ht,heq⟩ := signed_factor hne
  have heq' : δ * discSign n * a * (a + b*(n:ℤ)) = d * (t:ℤ)^2 := by
    simpa only [numerator,discSign,mul_assoc] using heq
  have htest : ∀ p j : ℕ, (n:ℝ) + C < p → Witness a b n p j → Odd j → chi d p = 1 := by
    intro p j hl w hj
    have hsmall : δ.natAbs < p := ((Finset.le_sup hδ).trans hT).trans_lt w.large
    have hunit : ¬ (p:ℤ) ∣ δ := by
      rw [Int.natCast_dvd]
      exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hδ0) hsmall
    have hodd : Odd p := w.prime.eq_two_or_odd'.resolve_left (ne_of_gt (h2.trans_lt w.large))
    rw [chi_prime w.prime hodd]
    obtain ⟨hu₁,hu₂⟩ := hu n (by omega)
    exact w.symbol_test h2 heq' (w.local_square hu₁ (hu₂ p w.prime hl) hj heven hunit hsq)
  refine ⟨δ,hδ,d,t,hd,ht,heq',?_,htest⟩
  by_contra! hr
  have htst := complete_of_primes ha hb hC hn hn' hp hd hr htest
  have hcrit := he.criterion ha hb heven hδ hd heq htst
  apply hex.2
  intro htop
  exact (Binomial.group_at_threshold E ha hb hE).2.2.mp htop hcrit


/-- Uniform escape for every fixed bound. This is the qualitative form
sufficient for the exact leading constant in Corollary 4.10. -/
theorem eventual_escape (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    (hp : NearbyPrimes) (he : ComparisonField F E a b)
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u, Admissible C u → excess F E a b u n →
      ∃ δ ∈ twists F, ∃ d : ℤ, ∃ t : ℕ, Squarefree d ∧ 0 < t ∧
        δ * discSign n * a * (a + b*(n:ℤ)) = d * (t:ℤ)^2 ∧ R < d.natAbs ∧
        ∀ p j : ℕ, (n:ℝ) + C < p → Witness a b n p j → Odd j → chi d p = 1 := by
  filter_upwards [eventually_primes hp hb C (modulus a b * (4*R)),
      eventually_gt_atTop (2*a.natAbs), eventually_ge_atTop b,
      eventually_ge_atTop (PrimeSupply.threshold F a b C),
      eventually_ge_atTop (PrimeSupply.threshold E a b 0),
      eventually_ge_atTop ((twists F).sup Int.natAbs)] with n hp' hn hn' hF hE hT
  exact escape F E he ha hb hC hn hn' hp' hF hE hT

end TaylorGalois.Extremal
