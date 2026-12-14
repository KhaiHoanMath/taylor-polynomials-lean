import TaylorGalois.FactorialResidueSupply
import TaylorGalois.FactorialResidueStepFinite
import TaylorGalois.FactorialSecondStrong
import TaylorGalois.TwoMeans

/-!
# Complete numerical shifted-family results for steps four, six and twelve

Primes congruent to one modulo four or three have favorable internal
Newton contact indices. The explicit residue window supplies an edge of
denominator `p` for these three steps in every degree at least 9000; a
small kernel-checked certificate supplies the remaining degrees from 50.
This bypasses the narrower unrestricted prime interval needed for a
general step. The sharp irreducibility result for steps at least three
removes all exceptional degrees.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Nat Central
open scoped Classical

private theorem residue_prime_square {m n p : ℕ} (hm : 0 < m) (hm12 : m ≤ 12)
    (hn : 9000 ≤ n) (hl : n < 2*p) : m*n+1 < p^2 := by
  have h1 := Nat.mul_lt_mul_of_pos_left hl hm
  have h2 := Nat.mul_le_mul_right p (show 2*m+1 ≤ p by omega)
  nlinarith

/-- The actual contact index for each fixed step is supplied together
with all numerical hypotheses of its Newton edge. -/
theorem second_residue_step_prime_of_large {m n B : ℕ} (hm : m=4 ∨ m=6 ∨ m=12)
    (hn : 9000 ≤ n) (hBn : 2*B ≤ n) :
    ∃ p j : ℕ, p.Prime ∧ B < p ∧ m < p ∧ n < 2*p ∧ p+3 ≤ n ∧
      m*n+1 < p^2 ∧ j < p ∧ j+p ≤ n ∧ p ∣ m*j+1 := by
  rcases hm with rfl | rfl | rfl
  · obtain ⟨p, hp, hBp, hl, hu, hbound, hmod⟩ :=
      Factorial.shifted_residue_prime_window (d := 4) hn hBn (Or.inr rfl)
    let j := (p-1)/4
    have he : 4*j+1=p := by dsimp [j]; omega
    refine ⟨p, j, hp, hBp, by omega, hl, hu,
      residue_prime_square (by decide) (by decide) hn hl, by omega, by omega, ?_⟩
    simpa only [he] using (dvd_refl p)
  · obtain ⟨p, hp, hBp, hl, hu, hbound, hmod⟩ :=
      Factorial.shifted_residue_prime_window (d := 3) hn hBn (Or.inl rfl)
    have hp2 : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    let j := (p-1)/6
    have he : 6*j+1=p := by dsimp [j]; omega
    refine ⟨p, j, hp, hBp, by omega, hl, hu,
      residue_prime_square (by decide) (by decide) hn hl, by omega, by omega, ?_⟩
    simpa only [he] using (dvd_refl p)
  · obtain ⟨p, hp, hBp, hl, hu, hbound, hmod⟩ :=
      Factorial.shifted_residue_prime_window (d := 4) hn hBn (Or.inr rfl)
    have hp3 : p%3 ≠ 0 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have ht : ∃ t : ℕ, 0 < t ∧ t ≤ 5 ∧ 12 ∣ t*p-1 := by
      have hc : p%12=1 ∨ p%12=5 := by omega
      rcases hc with h | h
      · refine ⟨1, by decide, by decide, ?_⟩
        apply Nat.dvd_of_mod_eq_zero
        omega
      · refine ⟨5, by decide, by decide, ?_⟩
        apply Nat.dvd_of_mod_eq_zero
        omega
    obtain ⟨t, htpos, ht5, hdiv⟩ := ht
    let j := (t*p-1)/12
    have htp : t*p ≤ 5*p := Nat.mul_le_mul_right p ht5
    have he : 12*j+1=t*p := by
      have hpos : 0 < t*p := Nat.mul_pos htpos hp.pos
      have hd := Nat.mul_div_cancel' hdiv
      dsimp [j]
      omega
    refine ⟨p, j, hp, hBp, by omega, hl, hu,
      residue_prime_square (by decide) (by decide) hn hl, by omega, by omega, ?_⟩
    rw [he]
    exact dvd_mul_left p t

/-- The prime/contact theorem at cutoff fifty, joining the finite certificate
to the infinite residue-prime argument. -/
theorem second_residue_step_prime {m n B : ℕ} (hm : m=4 ∨ m=6 ∨ m=12)
    (hn : 50 ≤ n) (hBn : 2*B ≤ n) :
    ∃ p j : ℕ, p.Prime ∧ B < p ∧ m < p ∧ n < 2*p ∧ p+3 ≤ n ∧
      m*n+1 < p^2 ∧ j < p ∧ j+p ≤ n ∧ p ∣ m*j+1 := by
  by_cases hlarge : 9000 ≤ n
  · exact second_residue_step_prime_of_large hm hlarge hBn
  · exact ResidueStepCertificate.prime_contact hm hn (by omega) hBn

/-- For steps four, six and twelve, the full second-family Galois
conclusion holds in every degree `n≥max(50,2B,B_F)`. -/
theorem second_bounded_alternating_residue_steps
    (F : Type*) [Field F] [NumberField F] {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : m=4 ∨ m=6 ∨ m=12)
    (hn : 50 ≤ n) (hBn : 2*B ≤ n) (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 1 n b).map (algebraMap ℚ F)) := by
  have hm3 : 3 ≤ m := by rcases hm with rfl | rfl | rfl <;> decide
  have hi := second_bounded_irreducible_step_ge_three_sharp hb hm3 (by omega) hBn
  obtain ⟨p, j, hp, hBp, hmp, hl, hu, hsq, hj, hjn, hcontact⟩ :=
    second_residue_step_prime hm hn hBn
  apply alternating_field_of_edge F hi (sectionPoly_coeff_ne hb.nonzero (Nat.zero_le _))
    hp (by omega : 0 < m) hmp
  · rw [sectionPoly_degree hb.nonzero]
    exact hl
  · rw [sectionPoly_degree hb.nonzero]
    exact hu
  · rw [sectionPoly_degree hb.nonzero]
    exact hF
  · exact newton_edge hp hb hBp (by omega : 0 < m) hmp hl hsq hj hjn hcontact
  · exact Nat.lt_add_of_pos_right hp.pos

/-- Rational and relative irreducibility and the exact discriminant
classification for the three additional fixed steps, with no exceptions. -/
theorem second_bounded_classification_residue_steps
    (F : Type*) [Field F] [NumberField F] {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : m=4 ∨ m=6 ∨ m=12)
    (hn : 50 ≤ n) (hBn : 2*B ≤ n) (hF : Factorial.baseBound F ≤ n) :
    Irreducible (sectionPoly m 1 n b) ∧
      Irreducible ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ∧
      (Means.symmetric ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ↔
        ¬ IsSquare ((sectionPoly m 1 n b).map (algebraMap ℚ F)).discr) ∧
      (Means.alternating ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ↔
        IsSquare ((sectionPoly m 1 n b).map (algebraMap ℚ F)).discr) := by
  have hm3 : 3 ≤ m := by rcases hm with rfl | rfl | rfl <;> decide
  have hi := second_bounded_irreducible_step_ge_three_sharp hb hm3 (by omega) hBn
  let f := (sectionPoly m 1 n b).map (algebraMap ℚ F)
  have hs : f.Separable := hi.separable.map
  have hdeg : 8 ≤ f.natDegree := by
    dsimp [f]
    rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, sectionPoly_degree hb.nonzero]
    omega
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have hw : Means.witness f :=
    (gal_alternating_iff_order_witness (E := f.SplittingField) f hs hdeg).mp
      (second_bounded_alternating_residue_steps F hb hm hn hBn hF)
  obtain ⟨hS, hA⟩ := Means.labels f hdeg
  exact ⟨hi, hw.1, by simpa only [hw, true_and] using hS,
    by simpa only [hw, true_and] using hA⟩

end TaylorGalois.Mittag
