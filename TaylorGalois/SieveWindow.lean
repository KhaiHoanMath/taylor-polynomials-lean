import TaylorGalois.CountFieldSieve
import TaylorGalois.CountFieldSievePower
import TaylorGalois.CountFieldSieveDensity
import TaylorGalois.InertiaResults

/-!
# Uniform counts for reciprocal rows

A prime dividing the denominator at a fixed index is still usable throughout
a short interval of degrees once the lower endpoint provides enough margin.
All quantifiers over the multiplier array occur after the choice of constants.
-/

namespace TaylorGalois.Reciprocal
open Finset Filter Central PrimeSupply Sieve
open scoped Classical

variable {a : ℤ} {b n p j : ℕ}

def OddSupply (a : ℤ) (b C : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, 2^(n/1024) < ∏ p ∈ S, p ∧
    ∀ p ∈ S, n+C+n/200 < p ∧ ∃ j : ℕ, Witness a b n p j ∧ Odd j

theorem Witness.size (w : Witness a b n p j) (ha : a.natAbs ≤ n) : p ≤ (b+1)*n := by
  obtain ⟨c,hc,he⟩ := w.special
  have hz : c ≠ 0 := fun h => hc (h.symm ▸ dvd_zero _)
  have hd : p ≤ (a+(b:ℤ)*j).natAbs := by
    rw [he, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left p (Int.natAbs_pos.mpr hz)
  refine hd.trans ((Int.natAbs_add_le _ _).trans ?_)
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, add_mul, one_mul, add_comm (b*n)]
  exact Nat.add_le_add ha (Nat.mul_le_mul_left _ w.le)

theorem Witness.extend (w : Witness a b n p j) {m : ℕ} (h : n ≤ m) (hp : m < p) :
    Witness a b m p j := ⟨w.prime,hp,w.b_unit,w.pos,w.le.trans h,w.special⟩

theorem count_of_prime_product {S : Finset ℕ} (hn : b+1 ≤ n)
    (h : 2^(n/1024) < ∏ p ∈ S, p) (hu : ∀ p ∈ S, p ≤ (b+1)*n) :
    n ≤ 2048*(Nat.log 2 n + 1)*S.card := by
  have ht := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hl : 2^(n/1024) < 2^((Nat.log 2 n+1)*2*S.card) := by
    rw [pow_mul, pow_mul, sq, ← prod_const]
    exact h.trans_le (prod_le_prod' fun p hp =>
      (hu p hp).trans (Nat.mul_le_mul (hn.trans ht) ht))
  have hh : n/1024 < (Nat.log 2 n+1)*2*S.card := lt_of_not_ge fun h =>
    hl.not_ge (Nat.pow_le_pow_right (by decide) h)
  rw [show 2048 * (Nat.log 2 n + 1) * S.card =
    1024 * ((Nat.log 2 n+1)*2*S.card) by ring]
  omega

variable (F : Type*) [Field F] [NumberField F]
variable {C : ℝ}

/-- Admissibility is checked only on actual coefficients in positive degrees. -/
def Admissible (C : ℝ) (u : ℕ → ℕ → ℚ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → (∀ i ≤ m, u m i ≠ 0) ∧
    ∀ p : ℕ, p.Prime → (m:ℝ) + C < p → ∀ i ≤ m, padicValRat p (u m i) = 0

/-- The Galois group in the permutation action on the roots over a number field. -/
noncomputable def sectionRow (a : ℤ) (b : ℕ) (u : ℕ → ℕ → ℚ) (n : ℕ) :=
  (row a b n (u n)).map (Rat.castHom F)

def RowClassification (a : ℤ) (b : ℕ) (C : ℝ) : Prop :=
  ∀ u, Admissible C u → ∀ n, threshold F a b C ≤ n →
    let f := sectionRow F a b u n
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤)

theorem uniform_windows (ha : a ≠ 0) (hb : b ≠ 0) (hs : OddSupply a b ⌊C⌋₊)
    (hg : RowClassification F a b C) :
    ∃ N c : ℕ, ∀ u, Admissible C u → ∀ n ≥ N,
      ((Icc n (n+n/200)).filter (fun m => image (sectionRow F a b u m) ≠ ⊤)).card ≤
        c * (Nat.log 2 n+1)^3 * n.sqrt := by
  obtain ⟨c,hw⟩ := row_window F ha hb (b+1) 2048 200
  suffices ∀ᶠ n : ℕ in atTop, ∀ u, Admissible C u →
      ((Icc n (n+n/200)).filter (fun m => image (sectionRow F a b u m) ≠ ⊤)).card ≤
        c * (Nat.log 2 n+1)^3 * n.sqrt by
    obtain ⟨N,hN⟩ := eventually_atTop.1 this
    exact ⟨N,c,fun u hu n hn => hN n hn u hu⟩
  filter_upwards [hw, hs, eventually_ge_atTop a.natAbs, eventually_ge_atTop (b+1),
    eventually_ge_atTop (threshold F a b C)] with n hwin hs' ha' hb' hn
  obtain ⟨P,hl,hp⟩ := hs'
  have hp' : ∀ p ∈ P, p.Prime ∧ p ≤ (b+1)*n := by
    intro p h
    obtain ⟨j,w,-⟩ := (hp _ h).2
    exact ⟨w.prime,w.size ha'⟩
  intro u hu
  refine hwin P hp' (count_of_prime_product hb' hl fun p h => (hp' _ h).2) u
    (fun m h => (hu m (by have := (mem_Icc.mp h).1; omega)).1)
    (fun m h => hg u hu m (hn.trans (mem_Icc.mp h).1)) ?_
  intro m hm p h
  obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
  obtain ⟨hd,j,w,hj⟩ := hp p h
  have hf : (m:ℝ) + ⌊C⌋₊ + 1 ≤ p := by
    exact_mod_cast (show m + ⌊C⌋₊ + 1 ≤ p by omega)
  exact ⟨j,w.extend hm₁ (by omega),hj,(hu m (by omega)).2 p w.prime
    (by linarith [Nat.lt_floor_add_one C])⟩

/-- A single constant works in all degrees and for all admissible multiplier arrays. -/
def UniformCount (a : ℤ) (b : ℕ) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ u, Admissible C u → ∀ X : ℝ, 0 ≤ X →
    (((Icc 1 ⌊X⌋₊).filter (fun m => image (sectionRow F a b u m) ≠ ⊤)).card : ℝ) ≤
      K * X^(1/2+ε)

theorem uniform_count (ha : a ≠ 0) (hb : b ≠ 0) (hs : OddSupply a b ⌊C⌋₊)
    (hg : RowClassification F a b C) : UniformCount F a b C := by
  obtain ⟨N,c,h⟩ := uniform_windows F ha hb hs hg
  intro ε hε
  exact ⟨powerConst N c 200 ε,powerConst_pos _ _ _ hε,fun u hu _ hx =>
    global_power_real (by decide) hε (h u hu) hx⟩

open Frequency Topology

/-- A stronger estimate with an explicit logarithmic loss, uniform in the multipliers. -/
def LogCount (a : ℤ) (b : ℕ) (C : ℝ) : Prop :=
  ∃ K : ℕ, ∀ u, Admissible C u → ∀ X : ℕ,
    ((Icc 1 X).filter (fun m => image (sectionRow F a b u m) ≠ ⊤)).card ≤
      K * (Nat.log 2 X+1)^3 * X.sqrt

theorem uniform_log_count (ha : a ≠ 0) (hb : b ≠ 0) (hs : OddSupply a b ⌊C⌋₊)
    (hg : RowClassification F a b C) : LogCount F a b C := by
  obtain ⟨N,c,h⟩ := uniform_windows F ha hb hs hg
  exact ⟨globalConst N c 200,fun u hu => global_bound (by decide) (h u hu)⟩

theorem uniform_frequency (ha : a ≠ 0) (hb : b ≠ 0) (hs : OddSupply a b ⌊C⌋₊)
    (hg : RowClassification F a b C) (u) (hu : Admissible C u) :
    let f := sectionRow F a b u
    Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0)) := by
  obtain ⟨N,c,h⟩ := uniform_windows F ha hb hs hg
  refine triple_of_windows (f := sectionRow F a b u) (by decide) (h u hu) ?_
  filter_upwards [hs, eventually_ge_atTop 2, eventually_ge_atTop (threshold F a b C)]
    with n hs' hn hn'
  obtain ⟨S,hl,hp⟩ := hs'
  obtain ⟨p, hmem⟩ : S.Nonempty := by
    by_contra! hz
    rw [hz,prod_empty] at hl
    exact hl.not_ge (Nat.one_le_pow _ _ (by decide))
  obtain ⟨j,w,-⟩ := (hp p hmem).2
  refine ⟨(hg u hu n hn').1.separable,?_⟩
  rw [sectionRow,Polynomial.natDegree_map,w.degree (hu n (by omega)).1]
  exact hn

end TaylorGalois.Reciprocal
