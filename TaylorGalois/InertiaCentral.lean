import TaylorGalois.InertiaBinomial
import TaylorGalois.InertiaGroups
import TaylorGalois.CentralField
import TaylorGalois.CentralGroups

/-!
# Central-binomial sections with a coprime inertia index

A prime p in (n, 2n-3] with gcd(⌊p/2⌋, n) = 1 suffices. This gives
the classification in all prime degrees at least five and in degrees
two below an arbitrary prime at least seven.
-/

open Polynomial
open TaylorGalois.Reciprocal TaylorGalois.Binomial TaylorGalois.Inertia
open scoped Classical

namespace TaylorGalois.Central

variable {n p : ℕ}

/-- A window requiring one prime and a coprimality condition. -/
def CoprimeWindow (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n < p ∧ p + 3 ≤ 2*n ∧ (p/2).Coprime n

theorem alternating_of_coprime_window (F : Type*) [Field F] [NumberField F]
    (hw : CoprimeWindow n) (hF : UnramifiedAbove F n) :
    alt (central F n) ≤ image (central F n) := by
  obtain ⟨p,hp,hl,hr,hcop⟩ := hw
  exact alternating_of_cycles (central_irreducible_field F (by omega) hF)
    (natDegree_central F n) (by omega) (by omega) hcop
    (central_cycles (by omega) hp hl (by omega) (hF _ hp hl))

theorem field_of_coprime_window (F : Type*) [Field F] [NumberField F]
    (hw : CoprimeWindow n) (hF : UnramifiedAbove F n) : FieldGroup F n := by
  have ha := alternating_of_coprime_window F hw hF
  obtain ⟨p,_,_,_,_⟩ := hw
  exact field_of_lower F (by omega) (fun _ => hF) ha

theorem exact_of_coprime_window (hw : CoprimeWindow n) : ExactGroup n := by
  have ha := alternating_of_coprime_window ℚ hw (unramified_rat _)
  obtain ⟨p,_,_,_,_⟩ := hw
  exact classification (by omega) ha

/-- The same criterion applies uniformly to all admissible half rows. -/
theorem half_of_coprime_window (F : Type*) [Field F] [NumberField F]
    (hw : CoprimeWindow n) (hF : UnramifiedAbove F n) (u : ℕ → ℚ)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let f := (row 1 2 n u).map (Rat.castHom F)
    alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  obtain ⟨p,hp,hl,hr,hcop⟩ := hw
  have w := half_witness (by omega : 2 ≤ n) hp hl (by omega)
  have hi := half_irreducible_field F (by omega : 1 ≤ n) hF u hu hv
  rw [half_map] at hi
  have hd : ((row 1 2 n u).map (Rat.castHom F)).natDegree = n := by
    rw [natDegree_map, w.degree hu]
  exact large_of_cycles hi hd (by omega) (by omega) hcop
    (witness_cycles w hu (hv _ hp hl) (hF _ hp hl))

theorem coprime_window_of_prime (hn : 5 ≤ n) (hpr : n.Prime) : CoprimeWindow n := by
  have h : ∃ p : ℕ, p.Prime ∧ n < p ∧ p+3 ≤ 2*n := by
    by_cases hl : 24 ≤ n
    · obtain ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,h₄⟩ := Primes.three hl
      have := hr.eq_two_or_odd
      exact ⟨p,hp,by omega,by omega⟩
    by_cases h : 17 ≤ n
    · exact ⟨29, by norm_num, by omega, by omega⟩
    by_cases h : 11 ≤ n
    · exact ⟨17, by norm_num, by omega, by omega⟩
    by_cases h : 7 ≤ n
    · exact ⟨11, by norm_num, by omega, by omega⟩
    exact ⟨7, by norm_num, by omega, by omega⟩
  obtain ⟨p,hp,hl,hr⟩ := h
  exact ⟨p,hp,hl,hr,(hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by omega) (by omega))).symm⟩

theorem exact_prime (hn : 5 ≤ n) (hpr : n.Prime) : ExactGroup n :=
  exact_of_coprime_window (coprime_window_of_prime hn hpr)

theorem field_prime (F : Type*) [Field F] [NumberField F] (hn : 5 ≤ n)
    (hpr : n.Prime) (hF : UnramifiedAbove F n) : FieldGroup F n :=
  field_of_coprime_window F (coprime_window_of_prime hn hpr) hF

theorem coprime_window_of_add_two (hn : 5 ≤ n) (hp : (n+2).Prime) : CoprimeWindow n := by
  have ho := hp.eq_two_or_odd
  refine ⟨n+2,hp,by omega,by omega,?_⟩
  let j := (n+2)/2
  have he : j*2 - n = 1 := by unfold j; omega
  apply Nat.dvd_one.mp
  change Nat.gcd j n ∣ 1
  rw [← he]
  exact Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

theorem exact_of_add_two (hn : 5 ≤ n) (hp : (n+2).Prime) : ExactGroup n :=
  exact_of_coprime_window (coprime_window_of_add_two hn hp)

theorem field_of_add_two (F : Type*) [Field F] [NumberField F] (hn : 5 ≤ n)
    (hp : (n+2).Prime) (hF : UnramifiedAbove F n) : FieldGroup F n :=
  field_of_coprime_window F (coprime_window_of_add_two hn hp) hF

/-- An even-degree family, including degrees in which the sign test
is nontrivial, comes from primes congruent to three modulo four. -/
theorem coprime_window_of_add_three (hn : 6 ≤ n) (hp : (n+3).Prime)
    (h₄ : 4 ∣ n) : CoprimeWindow n := by
  refine ⟨n+3,hp,by omega,by omega,?_⟩
  let j := (n+3)/2
  have he : j*2 - n = 2 := by unfold j; omega
  have hg : Nat.gcd j n ∣ 2 := by
    rw [← he]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hg with hg|hg
  · exact hg
  have : 2 ∣ j := hg ▸ Nat.gcd_dvd_left j n
  unfold j at this
  omega

theorem exact_of_add_three (hn : 6 ≤ n) (hp : (n+3).Prime) (h₄ : 4 ∣ n) :
    ExactGroup n := exact_of_coprime_window (coprime_window_of_add_three hn hp h₄)

end TaylorGalois.Central
