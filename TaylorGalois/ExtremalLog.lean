import TaylorGalois.ExtremalEscape
import TaylorGalois.ExtremalSummation
import TaylorGalois.SieveEscape

/-!
# Logarithmic saving in the comparison

The only extra hypothesis here is the indicated consequence of
Siegel–Walfisz. A single prime per reduced progression suffices.
The unconditional maximum in ExtremalMain only uses fixed moduli.
-/

namespace TaylorGalois.Extremal
open Filter Sieve Reciprocal

/-- Prime existence in the interval of the paper, uniformly up to
every fixed power of the logarithm. -/
def PolylogPrimes (b : ℕ) (C : ℝ) : Prop :=
  ∀ D : ℕ, ∀ᶠ n : ℕ in atTop, PrimeWindow b C n ((Nat.log 2 n+1)^D)

variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    {a : ℤ} {b : ℕ} {C : ℝ}

open Finset

/-- The Chebyshev sum in a residue class. -/
noncomputable def thetaAP (n m r : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE n).filter (fun p => p ≡ r [MOD m]), Real.log p

/-- Uniform prime number theorem for polylogarithmic moduli. This is
a weaker input than the usual Siegel–Walfisz error estimate. -/
def UniformPNT : Prop :=
  ∀ D A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m r : ℕ,
    0 < m → m ≤ (Nat.log 2 n+1)^D → r.Coprime m →
    (A:ℝ) * |m.totient * thetaAP n m r - n| ≤ n

private theorem gap {t : ℝ} {n k b : ℕ}
    (hl : ((64*b:ℕ):ℝ) * |t - ((n+k:ℕ):ℝ)| ≤ ((n+k:ℕ):ℝ))
    (hu : ((64*b:ℕ):ℝ) * |t - ((n+2*k:ℕ):ℝ)| ≤ ((n+2*k:ℕ):ℝ)) :
    64*b*k ≤ 2*n + 3*k := by
  have h := mul_le_mul_of_nonneg_left
    (le_abs_self (t - ((n+k:ℕ):ℝ))) (Nat.cast_nonneg (α := ℝ) (64*b))
  have h' := mul_le_mul_of_nonneg_left
    (neg_le_abs (t - ((n+2*k:ℕ):ℝ))) (Nat.cast_nonneg (α := ℝ) (64*b))
  have hs := add_le_add (h.trans hl) (h'.trans hu)
  push_cast at hs
  have hx : 64*(b:ℝ)*k ≤ 2*n + 3*(k:ℝ) := by linarith
  exact_mod_cast hx

/-- Deduce the exact prime input from the uniform PNT. -/
theorem UniformPNT.polylog (hp : UniformPNT) (hb : 2 ≤ b) (C : ℝ) :
    PolylogPrimes b C := by
  intro D
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp D (64*b))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (8*b*(⌊C⌋₊+1))] with n hn hn'
  intro m hm hm' r hr
  let k := n / (8*b)
  have hk : ⌊C⌋₊+1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 8*b)).mpr
    (by rwa [mul_comm])
  have hk₀ : 0 < k := by omega
  have hkl : 8*b*k ≤ n := Nat.mul_div_le _ _
  have hku : n < 8*b*(k+1) := by
    apply lt_of_not_ge
    intro h
    have : k+1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 8*b)).mpr (by rwa [mul_comm])
    omega
  have hq (u : ℕ) (hu : n ≤ u) := hN u (hn.trans hu) m r hm
    (hm'.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hu) 1) _)) hr
  have hl := hq (n+k) (by omega)
  have hu := hq (n+2*k) (by omega)
  by_contra h
  have he : (Nat.primesLE (n+2*k)).filter (fun p => p ≡ r [MOD m]) =
      (Nat.primesLE (n+k)).filter (fun p => p ≡ r [MOD m]) := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    refine ⟨?_,fun ⟨⟨hp,hp'⟩,hpr⟩ => ⟨⟨by omega,hp'⟩,hpr⟩⟩
    rintro ⟨⟨hle,hpr⟩,hpm⟩
    refine ⟨⟨le_of_not_gt (fun hlt => h ?_),hpr⟩,hpm⟩
    have hC : C < k := (Nat.lt_floor_add_one C).trans_le (by exact_mod_cast hk)
    have hpk : (n:ℝ) + k < p := by exact_mod_cast hlt
    have hn₀ : 0 < n := (show 0 < 8*b*k by positivity).trans_le hkl
    refine ⟨p,hpr,hpm,by linarith,?_⟩
    nlinarith [Nat.mul_le_mul_left (2*b) hle]
  have hθ : thetaAP (n+2*k) m r = thetaAP (n+k) m r := by unfold thetaAP; rw [he]
  rw [hθ] at hu
  have hgap := gap hl hu
  nlinarith [Nat.mul_le_mul_left (8*b) hk₀, Nat.mul_le_mul_right k hb]


theorem polylog_escape (hp : PolylogPrimes b C) (he : ComparisonField F E a b)
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) (D : ℕ) :
    EscapesAt (twists F) a b C (excess F E a b)
      (fun n => (Nat.log 2 n+1)^3 * (Nat.log 2 n+1)^D) := by
  filter_upwards [hp ((3+D)*2+1), eventually_ge_atTop ((2:ℕ)^(4*modulus a b)),
      eventually_gt_atTop (2*a.natAbs), eventually_ge_atTop b,
      eventually_ge_atTop (PrimeSupply.threshold F a b C),
      eventually_ge_atTop (PrimeSupply.threshold E a b 0),
      eventually_ge_atTop ((twists F).sup Int.natAbs)] with n hp' hq hn hn' hF hE hT
  let L := Nat.log 2 n + 1
  have hq' : 4*modulus a b ≤ L :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hq).trans (Nat.le_succ _)
  have hm : modulus a b * (4*(L^3 * L^D)^2) ≤ L^((3+D)*2+1) := by
    rw [← mul_assoc,mul_comm (modulus a b),← pow_add,← pow_mul,pow_succ']
    exact Nat.mul_le_mul_right _ hq'
  exact escape F E he ha hb hC hn hn' (fun m h h' => hp' m h (h'.trans hm)) hF hE hT


/-- The first conclusion of Corollary 4.10, conditional solely on the
stated supply of primes for logarithmically growing moduli. -/
theorem comparison_log (hp : PolylogPrimes b C) (he : ComparisonField F E a b)
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) (B : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop, ∀ u, Admissible C u →
      (Binomial.CountField.count (excess F E a b u) ⌊X⌋₊ : ℝ) ≤
        c * √X / (1 + Real.log X)^B := by
  let D := ⌈B⌉₊
  have hT : ∀ δ ∈ twists F, δ ≠ 0 := fun _ hδ => (mem_twists.mp hδ).1.ne_zero
  have ha' : a ≠ 0 := fun hz => PrimeSupply.nonintegral ha hb (hz.symm ▸ dvd_zero _)
  obtain ⟨c,hc⟩ := escape_windows_variable hT ha' (by omega) (odd_supply ha hb ⌊C⌋₊)
    (fun n => (Nat.log 2 n+1)^D)
    (fun _ _ h => Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) _) _)
    (fun _ => by positivity) (polylog_escape F E hp he ha hb hC D)
  refine ⟨(2:ℝ)^D * ((4 + 6*200*(c*4^D) : ℕ) : ℝ), by positivity, ?_⟩
  exact real_log_bound (Nat.le_ceil B) (global_log_bound (by decide : 0 < 200) hc)

end TaylorGalois.Extremal
