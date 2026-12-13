import TaylorGalois.TailIrreducibleSlope
import TaylorGalois.TailPrime

/-!
# Irreducibility from the first edge at every prime dividing the leading coefficient

The complex-root calculation forces every nonconstant factor to use
at least one prime. The first edge in the reciprocal forces any such
prime to occur in only one factor, whose degree is at least the length
of the edge. For the exact twice-length case we also allow a separate
exclusion of a factor of half degree.
-/

namespace TaylorGalois.Tail
open Polynomial

variable {P f g : ℤ[X]} {M m : ℕ}

/-- A nonunit integral factor of P determines a prime divisor of M. -/
private theorem factor_prime (h₀ : P.coeff 0 = 1)
    (hr : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1)
    (hl : P.leadingCoeff = M) (hd : f ∣ P) (hn : ¬IsUnit f) :
    ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ (p:ℤ) ∣ f.leadingCoeff := by
  have h : ¬IsUnit f.leadingCoeff := fun h => hn (unit_factor h₀ hr hd h)
  obtain ⟨p,hp,hpf⟩ := Nat.exists_prime_and_dvd (mt Int.isUnit_iff_natAbs_eq.mpr h)
  have he : (p:ℤ) ∣ f.leadingCoeff := Int.natCast_dvd.mpr hpf
  refine ⟨p,hp,Int.natCast_dvd_natCast.mp ?_,he⟩
  obtain ⟨g,heq⟩ := hd
  rw [← hl,heq,leadingCoeff_mul]
  exact dvd_mul_of_dvd_left he _

/-- A prime dividing the leading coefficient of a factor occurs to
its full multiplicity in that factor. -/
private theorem factor_degree (hm : 0 < m) (hM : 1 < M) (hl : P.leadingCoeff = M)
    (he : ∀ i < m, P.reverse.coeff 0 ∣ P.reverse.coeff i)
    (hs : P.reverse.coeff m = 1)
    (hc : ∀ p : ℕ, p.Prime → p ∣ M → m.Coprime (padicValNat p M))
    (hfg : P = f*g) {p : ℕ} (hp : p.Prime) (hpd : p ∣ M)
    (hpf : (p:ℤ) ∣ f.leadingCoeff) :
    m ≤ f.natDegree ∧ ¬ (p:ℤ) ∣ g.leadingCoeff := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : f.reverse*g.reverse = P.reverse := by rw [hfg,reverse_mul_of_domain]
  have h0 : (f.reverse*g.reverse).coeff 0 = M := by rw [hr,coeff_zero_reverse,hl]
  obtain ⟨h₁,h₂⟩ := Edge.factor (p := p) (f := f.reverse) (g := g.reverse) hm
    (by rw [h0]; positivity)
    (by rw [hr]; exact he)
    (by rw [hr,hs]; exact fun h => (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one h))
    (by rw [h0,padicValInt.of_nat]; exact hc p hp hpd)
    (by rw [coeff_zero_reverse]; exact hpf)
  rw [coeff_zero_reverse] at h₂
  exact ⟨h₁.trans (reverse_natDegree_le _),h₂⟩


/-- Three ways to finish the irreducibility test. -/
def EdgeFinish (P : ℤ[X]) (M m : ℕ) : Prop :=
  (∃ p e : ℕ, p.Prime ∧ M = p^e) ∨ P.natDegree < 2*m ∨
    (P.natDegree = 2*m ∧ ∀ f : ℤ[X], f ∣ P → f.natDegree ≠ m)

theorem irreducible_of_edges (h₀ : P.coeff 0 = 1)
    (hr : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1)
    (hm : 0 < m) (hM : 1 < M) (hl : P.leadingCoeff = M)
    (he : ∀ i < m, P.reverse.coeff 0 ∣ P.reverse.coeff i)
    (hs : P.reverse.coeff m = 1)
    (hc : ∀ p : ℕ, p.Prime → p ∣ M → m.Coprime (padicValNat p M))
    (ht : EdgeFinish P M m) : Irreducible (P.map (Int.castRingHom ℚ)) := by
  have hprim : P.IsPrimitive := by
    intro r hd
    apply isUnit_of_dvd_one
    rw [← h₀]
    exact (C_dvd_iff_dvd_coeff r P).mp hd 0
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  constructor
  · intro h
    rw [leadingCoeff,natDegree_eq_zero_of_isUnit h,h₀] at hl
    omega
  intro f g hfg
  by_contra! h
  have hf := dvd_of_mul_right_eq g hfg.symm
  have hg := dvd_of_mul_left_eq f hfg.symm
  obtain ⟨p,hp,hpM,hpf⟩ := factor_prime h₀ hr hl hf h.1
  obtain ⟨q,hq,hqM,hqg⟩ := factor_prime h₀ hr hl hg h.2
  obtain ⟨hd,hpg⟩ := factor_degree hm hM hl he hs hc hfg hp hpM hpf
  obtain ⟨hd',_⟩ := factor_degree hm hM hl he hs hc (hfg.trans (mul_comm f g)) hq hqM hqg
  have hn : f*g ≠ 0 := by
    rw [← hfg]
    intro hz
    simp [hz] at h₀
  have hdeg : P.natDegree = f.natDegree + g.natDegree :=
    hfg ▸ natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rcases ht with ⟨r,e,hr',heq⟩|hdeg'|⟨hdeg',hdv⟩
  · rw [heq] at hpM hqM
    have hp' := (Nat.prime_dvd_prime_iff_eq hp hr').mp (hp.dvd_of_dvd_pow hpM)
    have hq' := (Nat.prime_dvd_prime_iff_eq hq hr').mp (hq.dvd_of_dvd_pow hqM)
    exact hpg ((hp'.trans hq'.symm).symm ▸ hqg)
  · omega
  · exact hdv f hf (by omega)

end TaylorGalois.Tail
