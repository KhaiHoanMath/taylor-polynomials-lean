import TaylorGalois.WindowBlockCost

/-!
# Start points for the subprogressions of strides two and three

The first index is just above |a|/7. For stride two we divide
out a possible common factor of two. For stride three we can
choose between two consecutive starting indices.
-/

namespace TaylorGalois.PrimeSupply
open Nat

variable {a : ℤ} {b n t : ℕ}

private theorem shift7 (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    {u : ℕ} (hu : a.natAbs < 7*u) :
    ∃ A : ℕ, 0 < A ∧ A.Coprime b ∧ a + (b : ℤ) * u = A := by
  have hl := Nat.mul_le_mul_right u hb
  have hp : 0 < a + (b : ℤ) * u := by rw [← Int.natCast_mul]; omega
  let A := (a + (b : ℤ) * u).toNat
  have hA : (A : ℤ) = a + b * (u : ℤ) := Int.toNat_of_nonneg hp.le
  refine ⟨A, by omega, Nat.coprime_of_dvd ?_, hA.symm⟩
  intro p hpr hpa hpb
  have hd₁ := Int.natCast_dvd_natCast.mpr hpa
  rw [hA] at hd₁
  have hd₂ : (p : ℤ) ∣ (b : ℤ) * u :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpb) _
  have hd₃ : p ∣ a.natAbs := Int.natCast_dvd.mp (by simpa using dvd_sub hd₁ hd₂)
  exact hpr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd₃ h) hpb

def Start (a : ℤ) (b n t : ℕ) : Prop :=
  ∃ u d g A z : ℕ, 0 < u ∧ 500*u ≤ n ∧ ¬ t ∣ u ∧
    0 < A ∧ A.Coprime d ∧ 2 ≤ d ∧ 0 < g ∧ a + (b : ℤ)*u = (g : ℤ)*A ∧
    b*t = g*d ∧ z.Prime ∧ z ∣ d ∧
    ∀ L : ℕ, 997*n ≤ 1000*(t*L) → 2^(163*n/100) < d^L * z^(L.factorial.factorization z)

theorem start_two (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : 2^80 ≤ n) (ha : 100*a.natAbs ≤ n) : Start a b n 2 := by
  let u := 6*(a.natAbs/42)+7
  obtain ⟨A,hA,hc,he⟩ := shift7 (u := u) h hb (by omega)
  by_cases h2 : 2 ∣ A
  · obtain ⟨z,hz,hzb,hcost⟩ := step_two_cost hn hb
    obtain ⟨q,hq⟩ := h2
    refine ⟨u,b,2,q,z, by omega, by omega, by omega,by omega,?_,by omega,by decide,
      ?_,Nat.mul_comm ..,hz,hzb,hcost⟩
    · exact Nat.Coprime.of_dvd_left (by rw [hq]; exact dvd_mul_left _ _) hc
    · rw [he,hq]; simp
  obtain ⟨z,hz,hzb,hcost⟩ := step_two_cost hn (show 7 ≤ b*2 by omega)
  refine ⟨u,b*2,1,A,z,by omega,by omega,by omega,hA,?_,by omega,by decide,
    by simp [he], by omega,hz,hzb,hcost⟩
  exact hc.mul_right (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm


theorem start_three (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : 2^80 ≤ n) (ha : 100*a.natAbs ≤ n) : Start a b n 3 := by
  let u := 6*(a.natAbs/42)+7
  have aux (i A : ℕ) (hi : i = u ∨ i = u+1) (hA : 0 < A) (hc : A.Coprime b)
      (he : a + (b : ℤ)*i = A) (hp : ¬3 ∣ A) : Start a b n 3 := by
    refine ⟨i,b*3,1,A,3,by omega,by omega,by omega,hA,?_,by omega,by decide,
      by simp [he],by omega,prime_three,dvd_mul_left _ _,fun _ => step_three_cost hn (by omega)⟩
    exact hc.mul_right (prime_three.coprime_iff_not_dvd.mpr hp).symm
  obtain ⟨A,hA,hc,he⟩ := shift7 (u := u) h hb (by omega)
  by_cases h3 : 3 ∣ A
  · obtain ⟨B,hB,hc',he'⟩ := shift7 (u := u+1) h hb (by omega)
    apply aux (u+1) B (.inr rfl) hB hc' he'
    have hba : B = A + b := by
      push_cast at he'
      rw [mul_add, mul_one, ← add_assoc, he] at he'
      omega
    have h₀ := prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h3 hc)
    omega
  exact aux u A (.inl rfl) hA hc he h3

end TaylorGalois.PrimeSupply

