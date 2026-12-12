import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Central-binomial prime certificates

All inequalities here use integer arithmetic. The indices are the
variables in the packet, so that the coprimality test and its use
for arbitrary block systems have the same form.
-/

namespace TaylorGalois.Central

def Good (n j : ℕ) : Prop :=
  (2*j+1).Prime ∧ n < 2*j ∧ j < n ∧ n < (n-j)^2

def Packet (n : ℕ) : Prop :=
  ∃ i j k, Good n i ∧ Good n j ∧ Good n k ∧
    i.Coprime j ∧ i.Coprime k ∧ j.Coprime k

private def Row (a b i j k : ℕ) : Prop :=
  (2*i+1).Prime ∧ (2*j+1).Prime ∧ (2*k+1).Prime ∧
  i ≤ j ∧ j ≤ k ∧ b < 2*i ∧ k < a ∧ a < (a-k)^2 ∧
  i.gcd j = 1 ∧ i.gcd k = 1 ∧ j.gcd k = 1

private theorem cover {a : ℕ} (b i j k : ℕ) (row : Row a b i j k)
    (rest : ∀ n, b+1 ≤ n → n ≤ 1530621 → Packet n) :
    ∀ n, a ≤ n → n ≤ 1530621 → Packet n := by
  intro n hlo hlast
  by_cases h : b+1 ≤ n
  · exact rest n h hlast
  obtain ⟨hi,hj,hk,hij,hjk,hb,ha,hs,h1,h2,h3⟩ := row
  have hh (t : ℕ) (hp : (2*t+1).Prime) (ht : i ≤ t) (hk' : t ≤ k) : Good n t := by
    refine ⟨hp, by omega, by omega, ?_⟩
    have h3' : a-k ≤ n-t := by omega
    have he : n + (a-k) ≤ a + (n-t) := by omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h3'
    rw [hd] at he ⊢
    have : 1 ≤ a-k := by omega
    nlinarith [Nat.mul_le_mul_right d this]
  exact ⟨i,j,k,hh i hi le_rfl (by omega),hh j hj hij hjk,hh k hk (by omega) le_rfl,h1,h2,h3⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every row of the three-prime table, with overlaps removed. -/
theorem packets : ∀ n, 65 ≤ n → n ≤ 1530621 → Packet n := by
  refine cover (a := 65) 101 51 53 56 (by norm_num [Row]) ?_
  refine cover (a := 102) 165 83 89 90 (by norm_num [Row]) ?_
  refine cover (a := 166) 261 131 146 153 (by norm_num [Row]) ?_
  refine cover (a := 262) 477 239 243 245 (by norm_num [Row]) ?_
  refine cover (a := 478) 885 443 453 455 (by norm_num [Row]) ?_
  refine cover (a := 886) 1665 833 848 849 (by norm_num [Row]) ?_
  refine cover (a := 1666) 3201 1601 1614 1625 (by norm_num [Row]) ?_
  refine cover (a := 3202) 6267 3134 3135 3143 (by norm_num [Row]) ?_
  refine cover (a := 6268) 12327 6164 6171 6173 (by norm_num [Row]) ?_
  refine cover (a := 12328) 24405 12203 12209 12210 (by norm_num [Row]) ?_
  refine cover (a := 24406) 48485 24243 24245 24248 (by norm_num [Row]) ?_
  refine cover (a := 48486) 96485 48243 48248 48263 (by norm_num [Row]) ?_
  refine cover (a := 96486) 192339 96170 96171 96173 (by norm_num [Row]) ?_
  refine cover (a := 192340) 383757 191879 191888 191895 (by norm_num [Row]) ?_
  refine cover (a := 383758) 766229 383115 383123 383138 (by norm_num [Row]) ?_
  refine cover (a := 766230) 1530621 765311 765323 765354 (by norm_num [Row]) ?_
  intros
  omega

/-- A candidate block size and block count cannot account for all three indices. -/
theorem Packet.avoid {n : ℕ} (h : Packet n) {m r : ℕ} (hm : 1 < m) (hr : 1 < r) :
    ∃ j, Good n j ∧ ¬m ∣ j ∧ ¬r ∣ j := by
  by_contra! hc
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := h
  have h' (t : ℕ) (ht : Good n t) : m ∣ t ∨ r ∣ t := or_iff_not_imp_left.mpr (hc t ht)
  have no {d a b : ℕ} (hd : 1 < d) (hab : a.Coprime b) (ha : d ∣ a) (hb : d ∣ b) : False :=
    hd.ne' (Nat.eq_one_of_dvd_coprimes hab ha hb)
  rcases h' i hi with i1|i2 <;> rcases h' j hj with j1|j2
  · exact no hm hij i1 j1
  · rcases h' k hk with k1|k2
    · exact no hm hik i1 k1
    · exact no hr hjk j2 k2
  · rcases h' k hk with k1|k2
    · exact no hm hjk j1 k1
    · exact no hr hik i2 k2
  · exact no hr hij i2 j2

/-- Single-prime certificates below 65, with the four exceptions isolated. -/
theorem small {n : ℕ} (hn : 5 ≤ n) (hu : n ≤ 64)
    (h6 : n ≠ 6) (h10 : n ≠ 10) (h12 : n ≠ 12) (h24 : n ≠ 24) :
    ∃ j, (2*j+1).Prime ∧ n < 2*j ∧ j+2 ≤ n ∧ n.gcd j = 1 := by
  by_cases h : n ≤ 5
  · have : n = 5 := by omega
    subst n
    exact ⟨3,by norm_num⟩
  by_cases h' : n ≤ 9
  · refine ⟨5,?_⟩
    have h7 : 7 ≤ n := by omega
    interval_cases n <;> norm_num
  by_cases h'' : n ≤ 11
  · have : n = 11 := by omega
    subst n
    exact ⟨9,by norm_num⟩
  by_cases h''' : n ≤ 21
  · refine ⟨11,?_⟩
    have h13 : 13 ≤ n := by omega
    interval_cases n <;> norm_num
  by_cases h22 : n = 22
  · subst n
    exact ⟨15,by norm_num⟩
  by_cases h23 : n = 23
  · subst n
    exact ⟨21,by norm_num⟩
  by_cases h45 : n ≤ 45
  · refine ⟨23,?_⟩
    have h25 : 25 ≤ n := by omega
    interval_cases n <;> norm_num
  · refine ⟨41,?_⟩
    have h46 : 46 ≤ n := by omega
    interval_cases n <;> norm_num

end TaylorGalois.Central
