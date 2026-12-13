import TaylorGalois.SieveMain
import TaylorGalois.SieveSharpLocal
import TaylorGalois.SieveSmall

/-!
# The uniform square-root estimate for reciprocal rows

Use one set of primes throughout each short interval. The squarefree
part varies with the degree, while the discriminant twist is drawn
from a fixed finite set depending only on the base field. The constants
in both the integer and the real bounds precede all choices of the array.
-/

namespace TaylorGalois.Reciprocal
open Finset Filter Central PrimeSupply Sieve
open scoped Classical

variable (F : Type*) [Field F] [NumberField F] {a : ℤ} {b : ℕ} {C : ℝ}

theorem sharp_windows (ha : a ≠ 0) (hb : b ≠ 0) (hs : OddSupply a b ⌊C⌋₊)
    (hg : RowClassification F a b C) (hsmall : SmallClassBound (b+1) 2048) :
    ∃ N c : ℕ, ∀ u, Admissible C u → ∀ n ≥ N,
      ((Icc n (n+n/200)).filter (fun m => image (sectionRow F a b u m) ≠ ⊤)).card ≤
        c * n.sqrt := by
  have hT : ∀ δ ∈ twists F, δ ≠ 0 := fun _ hδ => (mem_twists.mp hδ).1.ne_zero
  obtain ⟨c,hw⟩ := eventual_sharp_local_bound hT ha hb hsmall
  suffices ∀ᶠ n : ℕ in atTop, ∀ u, Admissible C u →
      ((Icc n (n+n/200)).filter (fun m => image (sectionRow F a b u m) ≠ ⊤)).card ≤
        c * n.sqrt by
    obtain ⟨N,hN⟩ := eventually_atTop.1 this
    exact ⟨N,c,fun u hu n hn => hN n hn u hu⟩
  filter_upwards [hw, hs, eventually_ge_atTop a.natAbs, eventually_ge_atTop (b+1),
    eventually_ge_atTop (threshold F a b C), eventually_ge_atTop 2,
    eventually_ge_atTop ((twists F).sup Int.natAbs)] with n hwin hs' ha' hb' hn hn' ht
  obtain ⟨P,hl,hp⟩ := hs'
  have hp' : ∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ (b+1)*n := by
    intro p h
    obtain ⟨j,w,-⟩ := (hp _ h).2
    exact ⟨w.prime,w.large,w.size ha'⟩
  intro u hu
  apply hwin P hp' (count_of_prime_product hb' hl fun p h => (hp' _ h).2.2)
  · intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp (mem_filter.mp hm).1
    exact ⟨by omega,by omega⟩
  · intro m hm
    obtain ⟨hm,hx⟩ := mem_filter.mp hm
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    have hm' : 1 ≤ m := by omega
    refine tests_of_exception (ht.trans hm₁) (hu m hm').1 (hg u hu m (hn.trans hm₁)) ?_ hx
    intro p h
    obtain ⟨hd,j,w,hj⟩ := hp p h
    have hf : (m:ℝ) + ⌊C⌋₊ + 1 ≤ p := by
      exact_mod_cast (show m + ⌊C⌋₊ + 1 ≤ p by omega)
    exact ⟨j,w.extend hm₁ (by omega),hj,(hu m hm').2 p w.prime
      (by linarith [Nat.lt_floor_add_one C])⟩

/-- The integer form of (1.6), with a single constant for all admissible arrays. -/
def SharpCount (a : ℤ) (b : ℕ) (C : ℝ) : Prop :=
  ∃ K : ℕ, ∀ u, Admissible C u → ∀ X : ℕ,
    ((Icc 1 X).filter (fun m => image (sectionRow F a b u m) ≠ ⊤)).card ≤ K * X.sqrt

/-- Equation (1.6) for all nonnegative real cutoffs. -/
def SharpCountReal (a : ℤ) (b : ℕ) (C : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ u, Admissible C u → ∀ X : ℝ, 0 ≤ X →
    (((Icc 1 ⌊X⌋₊).filter (fun m => image (sectionRow F a b u m) ≠ ⊤)).card : ℝ) ≤
      K * Real.sqrt X

theorem sharp_count_real (h : SharpCount F a b C) : SharpCountReal F a b C := by
  obtain ⟨K,hK⟩ := h
  refine ⟨(K : ℝ)+1, by positivity, fun u hu X hx => ?_⟩
  have hb := Nat.cast_le (α := ℝ) |>.mpr (hK u hu ⌊X⌋₊)
  rw [Nat.cast_mul] at hb
  refine hb.trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
  apply Real.le_sqrt_of_sq_le
  exact le_trans (by exact_mod_cast Nat.sqrt_le' ⌊X⌋₊) (Nat.floor_le hx)

theorem sharp_count_of_small_classes (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C)
    (hsmall : SmallClassBound (b+1) 2048) : SharpCount F a b C := by
  have ha : a ≠ 0 := fun hz => nonintegral h hb (hz.symm ▸ dvd_zero _)
  obtain ⟨N,c,hwin⟩ := sharp_windows F ha (by omega) (odd_supply h hb ⌊C⌋₊)
    (classification F h hb hC) hsmall
  exact ⟨globalConst N c 200,fun u hu => global_sqrt_bound (by decide) (hwin u hu)⟩

open Frequency Topology

/-- Theorem B of the December revision. The exceptional count is uniform
over the full triangular array and loses no power of the logarithm. -/
theorem theorem_B_sharp (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    RowClassification F a b C ∧ SharpCount F a b C ∧ SharpCountReal F a b C ∧
    ∀ u, Admissible C u → let f := sectionRow F a b u
      Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0)) := by
  have hcount := sharp_count_of_small_classes F h hb hC (small_classes (b+1) 2048)
  have hold := theorem_B F h hb hC
  exact ⟨hold.1,hcount,sharp_count_real F hcount,hold.2.2.2⟩

end TaylorGalois.Reciprocal
