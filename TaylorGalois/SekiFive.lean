import TaylorGalois.SekiTerminal
import TaylorGalois.PrimeSupplySubprogression

/-!
# A short second cycle for denominator five

Above 0.835 n and up to n + C, every prime divisor of one of the
selected denominators occurs with multiplier four. These primes are
at least 0.935 n and lie in a single residue class modulo five. Use
a factorial divisibility on that subprogression to pay for them.
-/

namespace TaylorGalois.PrimeSupply
open Nat Finset Reciprocal

namespace Terminal

variable {A m n p C : ℕ}

private theorem quotient_four (hc : A.Coprime 5)
    (h₁ : 374*n ≤ 100*A) (h₂ : 100*(A+5*m) ≤ 501*n)
    (hp : 167*n/200 < p) (hp' : 100*p ≤ 101*n)
    {i : ℕ} (hi : i ≤ m) (hd : p ∣ A + 5*i) : A + 5*i = 4*p := by
  obtain ⟨k,hk⟩ := hd
  have hk₁ : 3 < k := Nat.lt_of_mul_lt_mul_left (a := p) (by omega)
  have hk₂ : k < 6 := Nat.lt_of_mul_lt_mul_left (a := p) (by omega)
  by_cases he : k = 4
  · rw [hk, he, Nat.mul_comm]
  rw [show k = 5 by omega] at hk
  have hd : 5 ∣ A := by
    have hdiv : 5 ∣ A+5*i := by rw [hk]; exact dvd_mul_left _ _
    simpa using Nat.dvd_sub hdiv (dvd_mul_right 5 i)
  have := hc.symm.eq_one_of_dvd hd
  omega

private theorem residue_bound (hn : 2^80 ≤ n) (hc : A.Coprime 5)
    (h₁ : 374*n ≤ 100*A) (h₂ : 100*(A+5*m) ≤ 501*n)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 167*n/200 < p ∧ 100*p ≤ 101*n ∧
      ∃ i ≤ m, p ∣ A + 5*i) :
    (∏ p ∈ s, p) ≤ 2^(10*(3*n/200+2)) := by
  let L := 3*n/200+2
  let r := (187*(n:ℤ))/200
  let y := r + (-A-r)%5
  have ht (i : ℕ) (hi : i < L) :
      0 < (y + ((5:ℕ) : ℤ) * i).natAbs ∧ (y + ((5:ℕ) : ℤ) * i).natAbs ≤ 68 * L := by
    unfold y r L at *
    omega
  have hh : ∀ p ∈ s, p.Prime ∧ L < p ∧ ∃ i < L, (p : ℤ) ∣ y + ((5:ℕ) : ℤ) * i := by
    intro p h
    obtain ⟨hpr,hp,hp',i,hi,hd⟩ := hs p h
    have he := quotient_four hc h₁ h₂ hp hp' hi hd
    have hlo : 187*n ≤ 200*p := by omega
    have hd' : 5 ∣ (p:ℤ) - y := by
      unfold y
      omega
    obtain ⟨t,ht'⟩ := hd'
    have ht₁ : 0 ≤ t := by unfold y r at ht'; omega
    have ht₂ : t.toNat < L := by unfold y r at ht'; unfold L; omega
    refine ⟨hpr, by unfold L; omega, t.toNat, ht₂, ?_⟩
    rw [Int.toNat_of_nonneg ht₁]
    change (p:ℤ) ∣ y + 5*t
    rw [← ht', add_sub_cancel]
  have hb := large_factors_upper (by decide : 0 < 5) ht hh
  have he := Nat.pow_le_pow_left (show 5*68*3 ≤ (2:ℕ)^10 by decide) L
  rw [← pow_mul] at he
  exact hb.trans he

private theorem lower_five (hn : 2^80 ≤ n) (hm : m = n/4-2) (h₁ : 374*n ≤ 100*A) :
    46^m * m ! ≤ progression A 5 m := by
  apply paired_lower (W := 46^2) (by omega) (by omega)
  · rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h₂ : 498*n ≤ 100*(A+5*(m-1)) := by omega
  have h₃ := Nat.mul_le_mul h₁ h₂
  have h₄ := Nat.pow_le_pow_left (show 4*m ≤ n by omega) 2
  nlinarith only [h₃,h₄,sq_nonneg n]

private theorem growth_five (hn : 2^80 ≤ n) (hm : m = n/4-2) :
    2^(n/512 + 10*(3*n/200+2) + 160*(167*n/200)/100) < 46^m * 5^(m !).factorization 5 := by
  apply weighted (k := 4) (u := 22) (v := 8) (by decide) (by decide) (by decide)
  have := factorial_part (m := m) (by decide : Nat.Prime 5)
  have := factorial_part (m := m/5) (by decide : Nat.Prime 5)
  omega


private theorem many_five (hn : 2^80 ≤ n) (hC : 100*C ≤ n) (hm : m = n/4-2)
    (hc : A.Coprime 5) (h₁ : 374*n ≤ 100*A) (h₂ : 100*(A+5*m) ≤ 501*n) :
    3 * n.sqrt < (above (progression A 5 m) (n+C)).card := by
  by_contra! hcard
  let P := progression A 5 m
  let D := 167*n/200
  let S := above P D
  let T := above P (n+C)
  let B := A+5*m
  have hA : 0 < A := by omega
  have hb : ∏ p ∈ S \ T, p ≤ 2^(10*(3*n/200+2)) := by
    apply residue_bound hn hc h₁ h₂
    intro p hp
    obtain ⟨hpS,hpT⟩ := mem_sdiff.mp hp
    obtain ⟨hf,hpD⟩ := mem_filter.mp hpS
    have hle : p ≤ n+C := by
      by_contra! h
      exact hpT (mem_filter.mpr ⟨hf,h⟩)
    obtain ⟨hpr,hdiv⟩ := (prime_factor_iff hA).mp hf
    exact ⟨hpr,hpD,by omega,hdiv⟩
  have hp : ∏ p ∈ S ∩ T, p ≤ B^(3*n.sqrt) := by
    calc
      _ ≤ ∏ _p ∈ S ∩ T, B := by
        apply prod_le_prod'
        intro p h
        obtain ⟨-,i,hi,hp⟩ := (prime_factor_iff hA).mp (mem_filter.mp (mem_inter.mp h).1).1
        exact (Nat.le_of_dvd (Nat.add_pos_left hA _) hp).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hi) A)
      _ = B^(S ∩ T).card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.add_pos_left hA _)
        ((card_le_card inter_subset_right).trans hcard)
  have ht : B^B.sqrt * (∏ p ∈ S ∩ T, p) ≤ 2^(n/512) := by
    apply (Nat.mul_le_mul_left _ hp).trans
    rw [← pow_add]
    exact trimmed_cost (by decide : 2 ≤ 5) hn (by omega) (by unfold B; omega)
  have hh : B^B.sqrt * (∏ p ∈ S, p) ≤ 2^(n/512 + 10*(3*n/200+2)) := by
    rw [← prod_inter_mul_prod_sdiff S T, ← Nat.mul_assoc, pow_add]
    exact Nat.mul_le_mul ht hb
  apply (growth_five hn hm).not_ge
  refine (excess_prod_lower_of_le hA hc (by decide : Nat.Prime 5) (dvd_refl _)
    (lower_five hn hm h₁)).trans ((excess_prod_primorial (N := D) hA hc).trans ?_)
  rw [pow_add]
  exact Nat.mul_le_mul hh (Primes.primorial_refined (by omega))

theorem outside_five {a : ℤ} (h : a.natAbs.Coprime 5)
    (hn : bound a 5 C ≤ n) (s : Finset ℕ) (hs : s.card ≤ 3*n.sqrt) :
    ∃ p j : ℕ, Witness a 5 n p j ∧ n+C < p ∧ 4*(n-j)+7 ≤ n ∧ j ∉ s := by
  have hh := hn
  unfold bound at hh
  let m := n/4-2
  obtain ⟨A,hA,hc,ha⟩ := positive_shift h (by decide) (u := n-m) (by omega)
  have hh' := ha
  norm_cast at hh'
  have hmany := many_five (n := n) (C := C) (m := m) (by omega) (by omega)
    rfl hc (by omega) (by omega)
  exact witness_of_many (by decide) hn hA ha (by omega) hmany
    (fun _ _ hp _ _ ↦ hp) s hs

end Terminal

/-- A terminal prime witness for denominator five. -/
theorem terminal_five {a : ℤ} {C n : ℕ} (h : a.natAbs.Coprime 5)
    (hn : bound a 5 C ≤ n) :
    ∃ p j : ℕ, Witness a 5 n p j ∧ n+C < p ∧ 4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬(n-j) ∣ n := by
  obtain ⟨s,hs,hs'⟩ := forbidden_indices n (by unfold bound at hn; omega)
  obtain ⟨p,j,hp,hl,hj,hnot⟩ := Terminal.outside_five h hn s hs
  exact ⟨p,j,hp,hl,hj,hs' j hp.le hnot⟩

end TaylorGalois.PrimeSupply
