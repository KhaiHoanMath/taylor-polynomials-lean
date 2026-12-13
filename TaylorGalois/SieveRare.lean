import TaylorGalois.SieveSharpMain

/-!
# A bounded number of small classes in the presence of exceptional primes

Only a fixed number of classes need be compared. If there were one too
many, delete the union of the primes missed by these classes alone.
At least half of the primes remain, so the weighted estimate applies
with twice the original constant.
-/

namespace TaylorGalois.Sieve
open Finset Filter
open scoped Classical

def allowance (B K : ℕ) := 4 + 2 * (256*(2*K)*B+1)

/-- At most one prime in H can fail the character test. -/
def Mostly (P : Finset ℕ) (H : ℕ) (d : ℤ) : Prop :=
  ∃ E : Finset ℕ, H * E.card ≤ P.card ∧ ∀ p ∈ P, p ∉ E → chi d p = 1

variable {P E : Finset ℕ} {B K : ℕ} {d : ℤ}

theorem Mostly.bias {H : ℕ} (h : Mostly P H d) (hH : 4 ≤ H) :
    (P.card:ℤ) ≤ 2 * ∑ p ∈ P, chi d p := by
  obtain ⟨E,hE,he⟩ := h
  have hc : 4 * E.card ≤ P.card :=
    (Nat.mul_le_mul_right _ hH).trans hE
  have hs : (∑ p ∈ P, ((1:ℤ) - chi d p)) ≤ 2 * (E.card:ℤ) := by
    calc
      _ = ∑ p ∈ P ∩ E, ((1:ℤ) - chi d p) := by
        symm
        exact sum_subset inter_subset_left fun p hp hnp => by
          rw [he p hp (fun hm => hnp (mem_inter.mpr ⟨hp,hm⟩)),sub_self]
      _ ≤ ∑ _ ∈ P ∩ E, (2:ℤ) := sum_le_sum fun p _ => by
        have := (abs_le.mp (chi_abs d p)).1
        omega
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        have hh := card_le_card (inter_subset_right : P ∩ E ⊆ E)
        omega
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
  omega

theorem small_classes_mostly (B K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ (Nat.log 2 n+1)^6) →
      (∀ d ∈ D, Mostly P (allowance B K) d) → D.card ≤ 256*(2*K)*B := by
  filter_upwards [small_classes_scaled B (2*K) 1] with n hn
  intro P hp hk D hd hm
  by_contra! hD
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hD)
  choose! E hE htest using (show ∀ d ∈ D, ∃ E : Finset ℕ,
    allowance B K * E.card ≤ P.card ∧ ∀ p ∈ P, p ∉ E → chi d p = 1 from hm)
  let T := U.biUnion E
  have hT : 2*T.card ≤ P.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < U.card by omega)
    calc
      _ = 2*U.card*T.card := by ring
      _ ≤ 2*U.card*(∑ d ∈ U, (E d).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ d ∈ U, 2*U.card*(E d).card := mul_sum _ _ _
      _ ≤ ∑ _ ∈ U, P.card := sum_le_sum fun d h =>
        (Nat.mul_le_mul_right _ (show 2*U.card ≤ allowance B K by unfold allowance; omega)).trans
          (hE d (hU h))
      _ = _ := by rw [sum_const,smul_eq_mul]
  have hc' : P.card ≤ 2*(P \ T).card := by
    have := card_le_card (show P ⊆ (P \ T) ∪ T by
      intro p hp'
      by_cases h : p ∈ T
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp',h⟩))
    have := card_union_le (P \ T) T
    omega
  have hk' : n ≤ 2*K*(Nat.log 2 n+1)*(P \ T).card :=
    hk.trans ((Nat.mul_le_mul_left _ hc').trans_eq (by ring))
  have hb := hn (P \ T) (fun p h => hp p (mem_sdiff.mp h).1) hk' U
    (fun d h => by simpa only [one_mul] using hd d (hU h)) (fun d h p h' =>
      htest d (hU h) p (mem_sdiff.mp h').1 (fun hh =>
        (mem_sdiff.mp h').2 (mem_biUnion.mpr ⟨d,h,hh⟩)))
  omega


/-- Convert a product loss into a fixed fractional loss in the number of
tests.  All constants are explicit in terms of the prime supply K. -/
theorem rare_size {n m H : ℕ} (hn : 2 ≤ n) (hm : m ≤ 2*n) (hk : 0 < K) (hh : 0 < H)
    (hcard : n ≤ K*(Nat.log 2 n+1)*P.card) (he : ∀ p ∈ E, n < p)
    (hprod : (∏ p ∈ E,p) ≤ 2^(m/(4*K*H))) : H*E.card ≤ P.card := by
  let L := Nat.log 2 n
  have hl : 1 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have hb : 2^(L*E.card) ≤ 2^(m/(4*K*H)) := by
    rw [pow_mul,← prod_const]
    exact (prod_le_prod' (fun p h =>
      (Nat.pow_log_le_self 2 (by omega : n ≠ 0)).trans (he p h).le)).trans hprod
  have hv := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K*H)).mp
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(K*(L+1)) by positivity)
  calc
    _ ≤ 2*(K*(2*L))*(H*E.card) := by gcongr; omega
    _ = L*E.card*(4*K*H) := by ring
    _ ≤ 2*n := hv.trans hm
    _ ≤ _ := by rw [mul_assoc 2]; exact Nat.mul_le_mul_left _ hcard

end TaylorGalois.Sieve
