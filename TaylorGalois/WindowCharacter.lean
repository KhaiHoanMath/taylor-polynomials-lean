import TaylorGalois.Primes

/-!
# Character-weighted factorials for the moduli 3 and 4

The two products interlace. Their valuation difference satisfies
a recursion obtained by stripping one factor p from every multiple.
-/

namespace TaylorGalois.Primes.Bias
open Nat Finset

def chi (d m : ℕ) : ℤ :=
  if m%d = 1 then 1 else if m%d = d-1 then -1 else 0

def pulse (d N : ℕ) : ℤ := if 1 ≤ N%d ∧ N%d < d-1 then 1 else 0

variable {d : ℕ} (hd : d = 3 ∨ d = 4)
include hd

theorem chi_mul (a b : ℕ) : chi d (a*b) = chi d a * chi d b := by
  have h : ∀ i j : Fin d, chi d (i.val*j.val) = chi d i.val * chi d j.val := by
    rcases hd with rfl|rfl <;> decide
  have hp : 0 < d := by omega
  have ht := h ⟨a%d,Nat.mod_lt _ hp⟩ ⟨b%d,Nat.mod_lt _ hp⟩
  simp only [chi, Nat.mod_mod, ← Nat.mul_mod] at ht
  exact ht

theorem step (m : ℕ) : pulse d (m+1) = pulse d m + chi d (m+1) := by
  unfold pulse chi
  rcases hd with rfl|rfl <;> split_ifs <;> omega


omit hd in
def side (d r N : ℕ) := ∏ i ∈ Icc 1 N, if i%d = r then i else 1

omit hd in
theorem side_pos (d r N : ℕ) : 0 < side d r N := by
  apply prod_pos
  intro i hi
  have := (mem_Icc.mp hi).1
  split <;> omega

omit hd in
theorem next_side (d r N : ℕ) :
    side d r (N+1) = side d r N * if (N+1)%d = r then N+1 else 1 := by
  unfold side
  rw [prod_Icc_succ_top (by omega)]

theorem interlace (N : ℕ) :
    (pulse d N = 1 → side d (d-1) N ≤ side d 1 N ∧ side d 1 N ≤ side d (d-1) N * (N+1)) ∧
    (pulse d N = 0 → side d 1 N ≤ side d (d-1) N ∧ side d (d-1) N ≤ side d 1 N * (N+1)) := by
  induction N with
  | zero => simp [side]
  | succ N ih =>
    have h := step hd N
    have hv : pulse d N = 0 ∨ pulse d N = 1 := by unfold pulse; split <;> simp
    rw [next_side, next_side]
    unfold chi at h
    by_cases h1 : (N+1)%d = 1
    · rw [if_pos h1] at h
      rw [if_pos h1,if_neg (show (N+1)%d ≠ d-1 by omega)]
      have hh := ih.2 (by unfold pulse at *; split_ifs at * <;> omega)
      simp only [mul_one]
      refine ⟨fun _ => ⟨hh.2, ?_⟩,fun _ => by omega⟩
      exact Nat.mul_le_mul hh.1 (by omega)
    rw [if_neg h1] at h
    rw [if_neg h1,mul_one]
    by_cases h2 : (N+1)%d = d-1
    · rw [if_pos h2] at h
      rw [if_pos h2]
      have hh := ih.1 (by unfold pulse at *; split_ifs at * <;> omega)
      refine ⟨fun _ => by omega, fun _ => ⟨hh.2, ?_⟩⟩
      exact Nat.mul_le_mul hh.1 (by omega)
    rw [if_neg h2] at h
    rw [if_neg h2,mul_one]
    exact ⟨fun hi => ⟨(ih.1 (by omega)).1, (ih.1 (by omega)).2.trans
      (Nat.mul_le_mul_left _ (by omega))⟩, fun hi => ⟨(ih.2 (by omega)).1,
        (ih.2 (by omega)).2.trans (Nat.mul_le_mul_left _ (by omega))⟩⟩


omit hd in
def delta (d p N : ℕ) : ℤ :=
  ((side d 1 N).factorization p : ℤ) - (side d (d-1) N).factorization p

theorem delta_step (p N : ℕ) :
    delta d p (N+1) = delta d p N + chi d (N+1) * (N+1).factorization p := by
  unfold delta chi
  rw [next_side, next_side]
  split_ifs <;> first | omega | (simp only [mul_one, factorization_mul (side_pos ..).ne'
    (Nat.succ_ne_zero _), Finsupp.add_apply, Int.natCast_add]; ring)

theorem recurse {p : ℕ} (hp : p.Prime) (N : ℕ) :
    delta d p N = chi d p * (pulse d (N/p) + delta d p (N/p)) := by
  induction N with
  | zero => simp [delta,side,pulse]
  | succ N ih =>
    rw [delta_step hd, ih, Nat.succ_div]
    by_cases h : p ∣ N+1
    · rw [if_pos h, step hd, delta_step hd]
      have he : p * (N/p+1) = N+1 := by
        have ha := Nat.mul_div_cancel' h
        rwa [Nat.succ_div, if_pos h] at ha
      have hχ : chi d (N+1) = chi d p * chi d (N/p+1) := by
        conv_lhs => rw [← he]
        exact chi_mul hd p _
      have hv : (N+1).factorization p = 1 + (N/p+1).factorization p := by
        conv_lhs => rw [← he]
        rw [factorization_mul hp.ne_zero (Nat.succ_ne_zero _), Finsupp.add_apply,
          hp.factorization_self]
      rw [hχ, hv]
      push_cast
      ring
    · rw [if_neg h, factorization_eq_zero_of_not_dvd h]
      simp


theorem delta_zero {p N : ℕ} (hp : p.Prime) (h : N < p) : delta d p N = 0 := by
  rw [recurse hd hp, Nat.div_eq_of_lt h]
  simp [delta,side,pulse]

theorem delta_bound {p : ℕ} (hp : p.Prime) (N : ℕ) :
    -(Nat.log p N : ℤ) ≤ delta d p N ∧ delta d p N ≤ Nat.log p N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < p
    · rw [delta_zero hd hp h]
      omega
    have hv := ih (N/p) (Nat.div_lt_self (hp.pos.trans_le (by omega)) hp.one_lt)
    rw [Nat.log_div_base] at hv
    have := Nat.log_pos hp.one_lt (show p ≤ N by omega)
    rw [recurse hd hp]
    unfold chi pulse
    split_ifs <;> omega

theorem delta_single {p N : ℕ} (hp : p.Prime) (h : N < p^2) :
    delta d p N = chi d p * pulse d (N/p) := by
  rw [recurse hd hp, delta_zero hd hp ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← sq])),
    add_zero]

end TaylorGalois.Primes.Bias

