import TaylorGalois.TailIrreducibleCore
import Mathlib.Analysis.Polynomial.Basic

/-!
# The examples with terminal coefficients 4 and 12

The equality case n = 6 for terminal coefficient 12 needs one more
observation. Every real cubic has a root, whereas the sextic is
strictly positive by completing squares.
-/

namespace TaylorGalois.Tail
open Polynomial Filter Finset

private theorem real_cubic {f : ℝ[X]} (hf : f.natDegree = 3) :
    ∃ x : ℝ, f.IsRoot x := by
  let g := f.comp (-X)
  have hdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hgdeg : 0 < g.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    simp [g,natDegree_comp,hf]
  have hl : g.leadingCoeff = -f.leadingCoeff := by
    simp [g,leadingCoeff_comp (show (-X:ℝ[X]).natDegree ≠ 0 by simp),hf]
    ring
  have hev (x : ℝ) : g.eval x = f.eval (-x) := by simp [g]
  rcases le_total 0 f.leadingCoeff with h|h
  · obtain ⟨y,hy⟩ := ((f.tendsto_atTop_of_leadingCoeff_nonneg hdeg h).eventually
      (eventually_ge_atTop 0)).exists
    obtain ⟨x,hx⟩ := ((g.tendsto_atBot_of_leadingCoeff_nonpos hgdeg (by linarith)).eventually
      (eventually_le_atBot 0)).exists
    change g.eval x ≤ 0 at hx
    rw [hev] at hx
    exact intermediate_value_univ (-x) y f.continuous ⟨hx,hy⟩
  · obtain ⟨x,hx⟩ := ((f.tendsto_atBot_of_leadingCoeff_nonpos hdeg h).eventually
      (eventually_le_atBot 0)).exists
    obtain ⟨y,hy⟩ := ((g.tendsto_atTop_of_leadingCoeff_nonneg hgdeg (by linarith)).eventually
      (eventually_ge_atTop 0)).exists
    change 0 ≤ g.eval y at hy
    rw [hev] at hy
    exact intermediate_value_univ x (-y) f.continuous ⟨hx,hy⟩

private theorem no_cubic (f : ℤ[X]) (hd : f ∣ inflated 11 4 6 1) :
    f.natDegree ≠ 3 := by
  intro he
  obtain ⟨x,hx⟩ := real_cubic (f := f.map (Int.castRingHom ℝ)) (by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int,he])
  have hp : 0 < ((inflated 11 4 6 1).map (Int.castRingHom ℝ)).eval x := by
    rw [show ((inflated 11 4 6 1).map (Int.castRingHom ℝ)).eval x =
        (x+1)^2/2 + 1/2 + x^2*(x+1)^2/2 + x^4*(3*(2*x+1)^2+17/2) by
      norm_num [inflated,integral,sum_range_succ,map_monomial]
      ring]
    positivity
  obtain ⟨g,hg⟩ := Polynomial.map_dvd (Int.castRingHom ℝ) hd
  rw [hg,eval_mul,IsRoot.def.mp hx,zero_mul] at hp
  exact hp.false


private theorem coprime_four {n : ℕ} (h : Even n) : Nat.Coprime 4 (n+1) :=
  (Nat.coprime_two_left.mpr (h.add_one)).pow_left 2

private theorem coprime_twelve {n : ℕ} (hn : 4 ≤ n) (h : Even n)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ 11+1) :
    (n+1-4).Coprime (padicValNat p (11+1)) := by
  change p ∣ 2^2 * 3 at hd
  rcases hp.dvd_mul.mp hd with h₂|h₃
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h₂)
    have h₂' : padicValNat 2 (11+1) = 2 := by
      change padicValNat 2 (2^2*3) = 2
      rw [padicValNat.mul (by decide) (by decide),padicValNat.pow,
        padicValNat.self (by decide),padicValNat.eq_zero_of_not_dvd (by decide)]
    rw [he,h₂',Nat.coprime_two_right,Nat.odd_iff]
    rw [Nat.even_iff] at h
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h₃
    have h₃' : padicValNat 3 (11+1) = 1 := by
      change padicValNat 3 (4*3) = 1
      rw [padicValNat.mul (by decide) (by decide),padicValNat.self (by decide),
        padicValNat.eq_zero_of_not_dvd (by decide)]
    rw [he,h₃']
    exact Nat.coprime_one_right _

theorem positive_eleven_six : Irreducible (positive 11 4 6) := by
  have ht : EdgeFinish (inflated 11 4 6 1) (11+1) ((6+1-4)*1) := by
    refine Or.inr (Or.inr ⟨?_,no_cubic⟩)
    rw [inflated_degree _ _ (by decide)]
  simpa using irreducible_inflated (N := 11) (k := 4) (n := 6) (d := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [mul_one] using coprime_twelve (n := 6) (by decide) (by decide)) ht

/-- All even degrees from six on, including multiples of three. -/
theorem positive_eleven_even {n : ℕ} (hn : 6 ≤ n) (h : Even n) :
    Irreducible (positive 11 4 n) := by
  rcases eq_or_ne n 6 with rfl|hne
  · exact positive_eleven_six
  have h₈ : 8 ≤ n := by rw [Nat.even_iff] at h; omega
  exact (positive_of_edges_iff (N := 11) (k := 4) (n := n) (by decide) (by decide)
    (by omega) (coprime_twelve (by omega) h) (by omega)).mpr (coprime_four h)

/-- The example with terminal coefficient 4 is covered by the prime-power test. -/
theorem positive_three_even {n : ℕ} (hn : 4 ≤ n) (h : Even n) :
    Irreducible (positive 3 4 n) := by
  have hc : (n+1-4).Coprime 2 := by
    rw [Nat.coprime_two_right,Nat.odd_iff]
    rw [Nat.even_iff] at h
    omega
  exact (positive_prime_power_iff (N := 3) (by decide) hn Nat.prime_two
    (by decide : 0 < 2) rfl hc).mpr (coprime_four h)


theorem positive_eleven_iff {n : ℕ} (hn : 6 ≤ n) :
    Irreducible (positive 11 4 n) ↔ Even n := by
  refine ⟨fun hi => ?_,positive_eleven_even hn⟩
  have hc : Nat.Coprime 4 (n+1) :=
    by_contra fun h => positive_reducible 11 (by decide) (by omega) h hi
  have h := Nat.coprime_two_left.mp (hc.of_dvd_left (by decide : 2 ∣ 4))
  rw [Nat.odd_iff] at h
  rw [Nat.even_iff]
  omega

theorem positive_three_iff {n : ℕ} (hn : 4 ≤ n) :
    Irreducible (positive 3 4 n) ↔ Even n := by
  refine ⟨fun hi => ?_,positive_three_even hn⟩
  have hc : Nat.Coprime 4 (n+1) :=
    by_contra fun h => positive_reducible 3 (by decide) hn h hi
  have h := Nat.coprime_two_left.mp (hc.of_dvd_left (by decide : 2 ∣ 4))
  rw [Nat.odd_iff] at h
  rw [Nat.even_iff]
  omega

open Frequency Topology

/-- An unconditional density consequence for composite terminal coefficients.
It suffices that every prime dividing any nonzero height vₚ(N+1)
also divide k. This includes every squarefree N+1. -/
theorem density_of_edge_heights {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (he : ∀ p : ℕ, p.Prime → p ∣ N+1 → ∃ r : ℕ, padicValNat p (N+1) ∣ k^r) :
    Tendsto (freq {n | Irreducible (positive N k n)}) atTop (𝓝 ((k.totient : ℝ)/k)) := by
  refine tendsto_of_error (tendsto_freq_sub_of_eventuallyEq ?_) (coprime_density hk)
  filter_upwards [eventually_ge_atTop (2*k)] with n hn
  refine ⟨fun hi => by_contra fun h => positive_reducible N hk (by omega) h hi,fun hc => ?_⟩
  have hcop : k.Coprime (n+1) := hc
  have hm := (Nat.coprime_sub_self_left (show k ≤ n+1 by omega)).mpr hcop.symm
  refine (positive_of_edges_iff hN hk (by omega) ?_ (by omega)).mpr hcop
  intro p hp hd
  obtain ⟨r,hr⟩ := he p hp hd
  exact (hm.pow_right r).of_dvd_right hr

end TaylorGalois.Tail
