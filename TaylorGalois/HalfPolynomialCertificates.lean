import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Finset.Card

/-!
# Prime certificates with an exclusion budget for half-integral rows

The certificates in this file retain the appendix's reduced cutoff.
They give enough distinct primes for every polynomial degree permitted
by `100 * (d + 2)^2 ≤ n`, throughout `n < 3000`. A prime distinguished
index between `n/2` and `n` is automatically coprime to `n`.
-/

namespace TaylorGalois.Primes.HalfPolynomial

open Finset

/-- A prime whose distinguished index is coprime to the section degree. -/
def Candidate (a : ℤ) (n p : ℕ) : Prop :=
  p.Prime ∧ 3 * n < 2 * p ∧ ∃ j : ℕ,
    2 ≤ j ∧ j + 2 ≤ n ∧ n < 2 * j ∧ j.Coprime n ∧ a + 2 * (j : ℤ) = p

/-- At least `d + 2` suitable primes, before at most `d` exclusions. -/
def Supply (a : ℤ) (n d : ℕ) : Prop :=
  ∃ s : Finset ℕ, d + 2 ≤ s.card ∧ ∀ p ∈ s, Candidate a n p

private theorem candidate_of_pair {a : ℤ} {n j p : ℕ}
    (hj : j.Prime) (hp : p.Prime) (he : a + 2 * (j : ℤ) = p)
    (hl : j + 2 ≤ n) (hu : n < 2 * j) (hP : 3 * n < 2 * p) :
    Candidate a n p := by
  refine ⟨hp, hP, j, hj.two_le, hl, hu, ?_, he⟩
  apply hj.coprime_iff_not_dvd.mpr
  intro hd
  have := Nat.eq_of_dvd_of_lt_two_mul (by omega : n ≠ 0) hd hu
  omega

private theorem band {a : ℤ} {L d : ℕ} (U : ℕ) (s : Finset ℕ)
    (hc : d + 2 ≤ s.card)
    (hs : ∀ p ∈ s, ∃ j : ℕ, j.Prime ∧ p.Prime ∧ a + 2 * (j : ℤ) = p ∧
      j + 2 ≤ L ∧ U < 2 * j ∧ 3 * U < 2 * p)
    (rest : ∀ n : ℕ, U + 1 ≤ n → n < 3000 → Supply a n d) :
    ∀ n : ℕ, L ≤ n → n < 3000 → Supply a n d := by
  intro n hn htop
  by_cases hu : n ≤ U
  · refine ⟨s, hc, ?_⟩
    intro p hp
    obtain ⟨j, hj, hpr, he, hL, hU, hP⟩ := hs p hp
    exact candidate_of_pair hj hpr he (by omega) (by omega) (by omega)
  exact rest n (by omega) htop

private theorem single {a : ℤ} {L d : ℕ} (s : Finset ℕ)
    (hc : d + 2 ≤ s.card) (hs : ∀ p ∈ s, Candidate a L p)
    (rest : ∀ n : ℕ, L + 1 ≤ n → n < 3000 → Supply a n d) :
    ∀ n : ℕ, L ≤ n → n < 3000 → Supply a n d := by
  intro n hn htop
  by_cases he : n = L
  · subst n
    exact ⟨s, hc, hs⟩
  exact rest n (by omega) htop

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem neg29_0 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → Supply (-29) n 0 := by
  refine band (L := 2900) 2999 {5693, 5657} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2861, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2843, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg27_0 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → Supply (-27) n 0 := by
  refine band (L := 2700) 2999 {5351, 5347} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2689, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2687, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg25_0 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-25) n 0 := by
  refine band (L := 2500) 2999 {4909, 4729} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2377, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg23_0 : ∀ n : ℕ, 2300 ≤ n → n < 3000 → Supply (-23) n 0 := by
  refine band (L := 2300) 2975 {4523, 4463} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2273, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2243, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2976) 2999 {5903, 5783} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2963, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2903, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg21_0 : ∀ n : ℕ, 2100 ≤ n → n < 3000 → Supply (-21) n 0 := by
  refine band (L := 2100) 2768 {4157, 4153} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2089, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2769) 2999 {5477, 5441} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2749, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2731, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg19_0 : ∀ n : ℕ, 1900 ≤ n → n < 3000 → Supply (-19) n 0 := by
  refine band (L := 1900) 2484 {3739, 3727} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1879, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1873, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2485) 2999 {4759, 4723} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg17_0 : ∀ n : ℕ, 1700 ≤ n → n < 3000 → Supply (-17) n 0 := by
  refine band (L := 1700) 2147 {3257, 3221} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1637, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1619, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2148) 2771 {4241, 4157} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2772) 2999 {5441, 5381} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2729, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2699, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg15_0 : ∀ n : ℕ, 1500 ≤ n → n < 3000 → Supply (-15) n 0 := by
  refine band (L := 1500) 1975 {2971, 2963} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1493, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1489, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1976) 2567 {3931, 3851} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1973, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1933, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2568) 2999 {5099, 5087} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2557, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2551, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg13_0 : ∀ n : ℕ, 1300 ≤ n → n < 3000 → Supply (-13) n 0 := by
  refine band (L := 1300) 1528 {2389, 2293} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1201, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1153, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1529) 1888 {2953, 2833} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1483, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1889) 2472 {3733, 3709} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1873, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1861, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2473) 2999 {4861, 4729} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2437, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg11_0 : ∀ n : ℕ, 1100 ≤ n → n < 3000 → Supply (-11) n 0 := by
  refine band (L := 1100) 1391 {2111, 2087} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1049, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1392) 1727 {2711, 2591} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1361, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1301, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1728) 2215 {3407, 3323} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1709, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1667, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2216) 2807 {4271, 4211} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2141, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2111, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2808) 2999 {5591, 5471} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2801, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2741, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg9_0 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (-9) n 0 := by
  refine band (L := 900) 1139 {1753, 1709} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨881, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨859, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1140) 1419 {2237, 2129} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1123, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1420) 1835 {2789, 2753} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1381, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1836) 2408 {3637, 3613} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1823, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1811, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2409) 2999 {4789, 4733} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg7_0 : ∀ n : ℕ, 700 ≤ n → n < 3000 → Supply (-7) n 0 := by
  refine band (L := 700) 820 {1279, 1231} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨643, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨619, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 821) 1020 {1567, 1531} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨787, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨769, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1021) 1324 {2011, 1987} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1009, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨997, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1325) 1644 {2551, 2467} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1279, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1237, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1645) 2052 {3187, 3079} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1597, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1543, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2053) 2684 {4051, 4027} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2029, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2017, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2685) 2999 {5347, 5227} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2677, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2617, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg5_0 : ∀ n : ℕ, 500 ≤ n → n < 3000 → Supply (-5) n 0 := by
  refine band (L := 500) 635 {977, 953} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨491, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨479, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 636) 795 {1229, 1193} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨617, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨599, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 796) 955 {1481, 1433} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨743, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨719, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 956) 1259 {1901, 1889} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨953, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨947, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1260) 1587 {2441, 2381} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1223, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1193, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1588) 2027 {3137, 3041} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1571, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1523, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2028) 2659 {4001, 3989} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2003, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1997, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2660) 2999 {5309, 5261} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2657, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2633, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg3_0 : ∀ n : ℕ, 400 ≤ n → n < 3000 → Supply (-3) n 0 := by
  refine band (L := 400) 460 {743, 691} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨373, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨347, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 461) 588 {911, 883} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨457, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨443, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 589) 767 {1171, 1151} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨587, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨577, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 768) 999 {1511, 1499} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨757, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨751, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1000) 1300 {1979, 1951} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨991, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨977, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1301) 1719 {2591, 2579} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1297, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1291, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1720) 2220 {3391, 3331} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1697, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1667, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2221) 2855 {4423, 4283} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2213, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2143, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2856) 2999 {5683, 5591} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2843, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2797, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg1_0 : ∀ n : ℕ, 400 ≤ n → n < 3000 → Supply (-1) n 0 := by
  refine band (L := 400) 488 {757, 733} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨379, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨367, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 489) 504 {877, 757} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨439, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨379, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 505) 584 {997, 877} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨499, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨439, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 585) 728 {1153, 1093} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨577, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨547, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 729) 920 {1453, 1381} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨727, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨691, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 921) 1104 {1753, 1657} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨877, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨829, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1105) 1344 {2137, 2017} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1009, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1345) 1704 {2593, 2557} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1297, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1279, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1705) 2168 {3313, 3253} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1657, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1627, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2169) 2840 {4273, 4261} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2137, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2131, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2841) 2999 {5581, 5437} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2791, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2719, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos1_0 : ∀ n : ℕ, 400 ≤ n → n < 3000 → Supply (1) n 0 := by
  refine single (L := 400) {787, 743} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 393, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 371, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 401) {797, 787} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 398, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 393, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 402) {743, 719} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 371, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 359, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 403) {797, 787} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 398, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 393, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 404) {787, 751} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 393, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 375, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 405) {797, 773} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 398, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 386, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 406) {787, 751} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 393, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 375, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 407) {811, 809} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 405, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 404, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 408) {743, 719} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 371, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 359, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 409) {811, 809} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 405, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 404, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 410) {787, 743} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 393, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 371, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 411) {809, 797} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 404, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 398, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 412) {811, 787} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 405, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 393, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 413) {823, 821} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 411, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 410, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 414) {743, 719} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 371, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 359, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 415) {827, 823} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 413, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 411, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 416) {827, 823} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 413, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 411, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 417) {827, 821} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 413, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 410, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 418) {827, 823} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 413, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 411, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 419) {829, 827} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 414, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 413, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine single (L := 420) {719, 683} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, 359, by decide, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨by norm_num, by decide, 341, by decide, by decide, by decide, by decide, by norm_num⟩
  ) ?_
  refine band (L := 421) 479 {839, 719} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨419, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨359, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 480) 575 {887, 863} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨443, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨431, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 576) 655 {1019, 983} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨509, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨491, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 656) 855 {1307, 1283} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨653, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨641, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 856) 1015 {1619, 1523} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨809, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨761, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1016) 1271 {2027, 1907} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1013, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨953, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1272) 1631 {2459, 2447} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1229, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1223, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1632) 2111 {3203, 3167} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1601, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1583, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2112) 2751 {4139, 4127} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2752) 2999 {5483, 5399} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2741, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2699, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos3_0 : ∀ n : ℕ, 400 ≤ n → n < 3000 → Supply (3) n 0 := by
  refine band (L := 400) 512 {797, 769} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨397, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨383, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 513) 672 {1021, 1009} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨509, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨503, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 673) 864 {1321, 1297} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨659, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨647, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 865) 1139 {1721, 1709} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨859, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨853, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1140) 1480 {2237, 2221} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1117, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1481) 1931 {2909, 2897} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1453, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1932) 2464 {3761, 3697} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1879, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1847, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2465) 2999 {4877, 4801} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2437, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos5_0 : ∀ n : ℕ, 500 ≤ n → n < 3000 → Supply (5) n 0 := by
  refine band (L := 500) 588 {919, 883} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨457, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨439, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 589) 700 {1087, 1051} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨541, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨523, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 701) 860 {1327, 1291} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨661, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨643, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 861) 1108 {1723, 1663} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨859, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨829, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1109) 1428 {2179, 2143} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1429) 1868 {2851, 2803} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1869) 2484 {3739, 3727} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1867, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1861, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2485) 2999 {4951, 4783} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos7_0 : ∀ n : ℕ, 700 ≤ n → n < 3000 → Supply (7) n 0 := by
  refine band (L := 700) 907 {1373, 1361} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨683, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨677, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 908) 1147 {1733, 1721} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨863, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1148) 1419 {2213, 2129} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1103, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1420) 1827 {2753, 2741} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1373, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1367, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1828) 2299 {3581, 3449} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1787, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1721, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2300) 2987 {4493, 4481} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2243, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2237, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2988) 2999 {5861, 5813} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2927, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2903, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos9_0 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (9) n 0 := by
  refine band (L := 900) 1148 {1783, 1723} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨887, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1149) 1495 {2267, 2243} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1117, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1496) 1951 {2971, 2927} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1481, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1952) 2548 {3907, 3823} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1949, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1907, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2549) 2999 {5087, 5051} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2539, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2521, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos11_0 : ∀ n : ℕ, 1100 ≤ n → n < 3000 → Supply (11) n 0 := by
  refine band (L := 1100) 1408 {2137, 2113} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1409) 1728 {2617, 2593} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1303, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1291, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1729) 2168 {3457, 3253} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1723, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1621, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2169) 2848 {4297, 4273} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2143, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2131, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2849) 2999 {5449, 5437} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2719, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2713, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos13_0 : ∀ n : ℕ, 1300 ≤ n → n < 3000 → Supply (13) n 0 := by
  refine band (L := 1300) 1719 {2591, 2579} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1289, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1283, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1720) 2231 {3407, 3347} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1697, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1667, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2232) 2807 {4271, 4211} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2099, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2808) 2999 {5591, 5519} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2789, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2753, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos15_0 : ∀ n : ℕ, 1500 ≤ n → n < 3000 → Supply (15) n 0 := by
  refine band (L := 1500) 1971 {3001, 2957} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1493, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1471, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1972) 2587 {3917, 3881} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1951, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1933, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2588) 2999 {5113, 5101} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2549, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2543, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos17_0 : ∀ n : ℕ, 1700 ≤ n → n < 3000 → Supply (17) n 0 := by
  refine band (L := 1700) 2220 {3343, 3331} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1663, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1657, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2221) 2892 {4423, 4339} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2203, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2161, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2893) 2999 {5791, 5683} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2887, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2833, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos19_0 : ∀ n : ℕ, 1900 ≤ n → n < 3000 → Supply (19) n 0 := by
  refine band (L := 1900) 2507 {3797, 3761} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1889, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1871, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2508) 2999 {4973, 4937} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos21_0 : ∀ n : ℕ, 2100 ≤ n → n < 3000 → Supply (21) n 0 := by
  refine band (L := 2100) 2751 {4159, 4127} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2053, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2752) 2999 {5519, 5503} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2749, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2741, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos23_0 : ∀ n : ℕ, 2300 ≤ n → n < 3000 → Supply (23) n 0 := by
  refine band (L := 2300) 2999 {4597, 4561} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2287, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2269, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos25_0 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (25) n 0 := by
  refine band (L := 2500) 2999 {4943, 4919} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos27_0 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → Supply (27) n 0 := by
  refine band (L := 2700) 2999 {5413, 5393} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2683, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos29_0 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → Supply (29) n 0 := by
  refine band (L := 2900) 2999 {5743, 5623} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨2857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2797, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg29_1 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → Supply (-29) n 1 := by
  refine band (L := 2900) 2999 {5693, 5657, 5573} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2861, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2843, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2801, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg27_1 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → Supply (-27) n 1 := by
  refine band (L := 2700) 2999 {5351, 5347, 5087} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2689, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2687, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2557, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg25_1 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-25) n 1 := by
  refine band (L := 2500) 2999 {4909, 4729, 4657} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2377, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2341, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg23_1 : ∀ n : ℕ, 2300 ≤ n → n < 3000 → Supply (-23) n 1 := by
  refine band (L := 2300) 2967 {4523, 4463, 4451} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2273, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2243, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2237, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2968) 2999 {5903, 5783, 5651} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2963, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2903, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2837, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg21_1 : ∀ n : ℕ, 2100 ≤ n → n < 3000 → Supply (-21) n 1 := by
  refine band (L := 2100) 2704 {4157, 4153, 4057} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2089, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2705) 2999 {5333, 5297, 5273} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2677, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2659, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2647, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg19_1 : ∀ n : ℕ, 1900 ≤ n → n < 3000 → Supply (-19) n 1 := by
  refine band (L := 1900) 2428 {3739, 3727, 3643} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1879, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1873, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1831, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2429) 2999 {4759, 4723, 4663} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2341, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg17_1 : ∀ n : ℕ, 1700 ≤ n → n < 3000 → Supply (-17) n 1 := by
  refine band (L := 1700) 2139 {3257, 3221, 3209} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1637, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1619, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1613, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2140) 2659 {4241, 4157, 3989} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2003, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2660) 2999 {5297, 5081, 4937} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2657, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2549, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg15_1 : ∀ n : ℕ, 1500 ≤ n → n < 3000 → Supply (-15) n 1 := by
  refine band (L := 1500) 1951 {2971, 2963, 2927} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1493, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1489, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1471, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1952) 2492 {3851, 3847, 3739} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1933, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1931, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1877, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2493) 2999 {4931, 4919, 4903} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg13_1 : ∀ n : ℕ, 1300 ≤ n → n < 3000 → Supply (-13) n 1 := by
  refine band (L := 1300) 1480 {2389, 2293, 2221} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1201, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1153, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1117, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1481) 1728 {2833, 2749, 2593} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1381, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1303, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1729) 2208 {3433, 3373, 3313} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1723, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1663, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2209) 2768 {4273, 4261, 4153} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2143, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2137, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2083, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2769) 2999 {5521, 5449, 5413} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2767, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2731, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2713, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg11_1 : ∀ n : ℕ, 1100 ≤ n → n < 3000 → Supply (-11) n 1 := by
  refine band (L := 1100) 1351 {2111, 2087, 2027} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1049, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1019, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1352) 1631 {2591, 2543, 2447} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1301, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1277, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1229, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1632) 2007 {3203, 3191, 3011} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1607, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1601, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1511, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2008) 2535 {3947, 3851, 3803} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1979, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1931, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1907, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2536) 2999 {5051, 4943, 4871} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2531, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2441, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg9_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (-9) n 1 := by
  refine band (L := 900) 1131 {1753, 1709, 1697} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨881, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨859, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨853, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1132) 1408 {2237, 2129, 2113} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1123, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1409) 1808 {2789, 2753, 2713} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1381, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1361, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1809) 2304 {3593, 3557, 3457} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1801, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1783, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1733, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2305) 2899 {4493, 4397, 4349} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2251, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2203, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2179, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2900) 2999 {5749, 5693, 5657} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2879, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2851, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2833, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg7_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (-7) n 1 := by
  refine band (L := 900) 1132 {1759, 1747, 1699} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨883, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨877, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨853, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1133) 1452 {2251, 2239, 2179} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1123, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1093, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1453) 1860 {2887, 2851, 2791} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1429, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1861) 2364 {3571, 3559, 3547} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1789, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1783, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1777, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2365) 2772 {4567, 4219, 4159} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2287, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2113, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2083, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2773) 2999 {5527, 5431, 5419} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2767, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2719, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2713, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg5_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (-5) n 1 := by
  refine band (L := 900) 1091 {1721, 1709, 1637} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨863, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨821, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1092) 1259 {1949, 1901, 1889} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨977, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨953, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨947, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1260) 1571 {2441, 2381, 2357} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1223, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1193, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1181, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1572) 1971 {3041, 2969, 2957} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1523, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1487, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1481, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1972) 2411 {3821, 3797, 3617} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1913, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1901, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1811, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2412) 2987 {4793, 4673, 4481} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2339, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2243, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2988) 2999 {5849, 5813, 5801} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2927, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2909, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2903, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg3_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (-3) n 1 := by
  refine band (L := 900) 1079 {1759, 1723, 1619} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨881, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨863, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨811, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1080) 1359 {2099, 2063, 2039} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1033, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1021, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1360) 1700 {2591, 2579, 2551} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1297, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1291, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1277, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1701) 2215 {3391, 3331, 3323} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1697, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1667, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1663, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2216) 2847 {4423, 4283, 4271} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2213, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2143, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2137, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2848) 2999 {5683, 5591, 5531} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2843, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2797, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2767, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg1_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (-1) n 1 := by
  refine band (L := 900) 1080 {1753, 1657, 1621} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨877, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨829, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨811, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1081) 1328 {2137, 2017, 1993} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1009, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨997, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1329) 1648 {2593, 2557, 2473} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1297, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1279, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1237, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1649) 2040 {3253, 3217, 3061} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1627, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1609, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1531, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2041) 2488 {4057, 4021, 3733} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2029, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2011, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1867, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2489) 2999 {4933, 4621, 4561} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2311, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2281, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos1_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (1) n 1 := by
  refine band (L := 900) 991 {1619, 1523, 1487} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨809, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨761, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨743, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 992) 1079 {1907, 1823, 1619} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨953, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨911, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨809, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1080) 1359 {2099, 2063, 2039} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1049, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1031, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1019, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1360) 1631 {2579, 2459, 2447} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1289, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1229, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1223, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1632) 2079 {3203, 3167, 3119} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1601, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1583, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1559, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2080) 2719 {4139, 4127, 4079} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2720) 2999 {5399, 5387, 5099} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2699, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2549, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos3_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (3) n 1 := by
  refine band (L := 900) 1139 {1777, 1721, 1709} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨887, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨859, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨853, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1140) 1427 {2237, 2221, 2141} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1117, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1428) 1771 {2801, 2749, 2657} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1373, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1327, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1772) 2259 {3469, 3449, 3389} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1733, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1723, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2260) 2859 {4481, 4409, 4289} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2239, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2203, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2143, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2860) 2999 {5717, 5689, 5669} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2843, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2833, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos5_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (5) n 1 := by
  refine band (L := 900) 1108 {1759, 1723, 1663} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨877, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨859, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨829, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1109) 1420 {2179, 2143, 2131} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1421) 1772 {2803, 2767, 2659} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1381, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1327, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1773) 2260 {3511, 3499, 3391} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1753, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1747, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2261) 2964 {4507, 4483, 4447} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2251, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2239, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2221, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2965) 2999 {5839, 5779, 5503} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2917, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2887, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2749, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos7_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (7) n 1 := by
  refine band (L := 900) 1067 {1733, 1721, 1601} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨863, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨797, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1068) 1315 {2129, 2069, 1973} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1031, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨983, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1316) 1627 {2621, 2609, 2441} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1307, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1301, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1217, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1628) 1979 {3221, 3209, 2969} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1607, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1601, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1481, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1980) 2507 {3833, 3821, 3761} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1913, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1907, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1877, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2508) 2999 {4889, 4793, 4721} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2441, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2393, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2357, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos9_1 : ∀ n : ℕ, 900 ≤ n → n < 3000 → Supply (9) n 1 := by
  refine band (L := 900) 1111 {1783, 1723, 1667} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨887, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨829, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1112) 1407 {2203, 2131, 2111} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1097, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1408) 1764 {2731, 2663, 2647} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1361, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1327, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1319, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1765) 2271 {3527, 3491, 3407} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1759, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1741, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1699, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2272) 2967 {4547, 4483, 4451} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2269, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2237, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2221, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2968) 2999 {5923, 5843, 5827} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2957, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2917, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2909, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos11_1 : ∀ n : ℕ, 1100 ≤ n → n < 3000 → Supply (11) n 1 := by
  refine band (L := 1100) 1392 {2137, 2113, 2089} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1393) 1648 {2617, 2593, 2473} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1303, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1291, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1231, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1649) 2112 {3253, 3229, 3169} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1621, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1609, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1579, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2113) 2512 {4177, 3877, 3769} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2083, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1933, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1879, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2513) 2999 {4957, 4789, 4597} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2293, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos13_1 : ∀ n : ℕ, 1300 ≤ n → n < 3000 → Supply (13) n 1 := by
  refine band (L := 1300) 1687 {2591, 2579, 2531} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1289, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1283, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1259, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1688) 2079 {3347, 3251, 3119} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1667, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1619, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1553, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2080) 2679 {4139, 4091, 4019} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2003, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2680) 2999 {5279, 5231, 5171} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2633, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2609, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2579, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos15_1 : ∀ n : ℕ, 1500 ≤ n → n < 3000 → Supply (15) n 1 := by
  refine band (L := 1500) 1944 {3001, 2957, 2917} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1493, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1471, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1451, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1945) 2528 {3881, 3877, 3793} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1933, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1931, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1889, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2529) 2999 {5021, 4969, 4933} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2503, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos17_1 : ∀ n : ℕ, 1700 ≤ n → n < 3000 → Supply (17) n 1 := by
  refine band (L := 1700) 2180 {3343, 3331, 3271} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1663, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1657, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1627, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2181) 2700 {4339, 4243, 4051} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2161, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2113, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2017, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2701) 2999 {5119, 5059, 5023} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2551, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2521, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2503, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos19_1 : ∀ n : ℕ, 1900 ≤ n → n < 3000 → Supply (19) n 1 := by
  refine band (L := 1900) 2395 {3797, 3761, 3593} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1889, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1871, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1787, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2396) 2999 {4733, 4721, 4637} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2357, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2351, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2309, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos21_1 : ∀ n : ℕ, 2100 ≤ n → n < 3000 → Supply (21) n 1 := by
  refine band (L := 2100) 2732 {4159, 4127, 4099} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2053, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2733) 2999 {5483, 5479, 5443} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2731, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2729, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2711, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos23_1 : ∀ n : ℕ, 2300 ≤ n → n < 3000 → Supply (23) n 1 := by
  refine band (L := 2300) 2864 {4597, 4561, 4297} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2287, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2269, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2137, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2865) 2999 {5737, 5689, 5557} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2833, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2767, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos25_1 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (25) n 1 := by
  refine band (L := 2500) 2999 {4943, 4919, 4871} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos27_1 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → Supply (27) n 1 := by
  refine band (L := 2700) 2999 {5413, 5393, 5381} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2683, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2677, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos29_1 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → Supply (29) n 1 := by
  refine band (L := 2900) 2999 {5743, 5623, 5563} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2797, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2767, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg29_2 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → Supply (-29) n 2 := by
  refine band (L := 2900) 2999 {5693, 5657, 5573, 5477} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2861, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2843, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2801, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2753, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg27_2 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → Supply (-27) n 2 := by
  refine band (L := 2700) 2999 {5351, 5347, 5087, 5059} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2689, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2687, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2557, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2543, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg25_2 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-25) n 2 := by
  refine band (L := 2500) 2999 {4909, 4729, 4657, 4597} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2377, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2341, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2311, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg23_2 : ∀ n : ℕ, 2300 ≤ n → n < 3000 → Supply (-23) n 2 := by
  refine band (L := 2300) 2927 {4523, 4463, 4451, 4391} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2273, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2243, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2237, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2207, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2928) 2999 {5783, 5651, 5531, 5483} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2903, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2837, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2777, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2753, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg21_2 : ∀ n : ℕ, 2100 ≤ n → n < 3000 → Supply (-21) n 2 := by
  refine band (L := 2100) 2675 {4157, 4153, 4057, 4013} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2089, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2017, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2676) 2999 {5297, 5273, 5197, 5081} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2659, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2647, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2609, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2551, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg19_2 : ∀ n : ℕ, 1900 ≤ n → n < 3000 → Supply (-19) n 2 := by
  refine band (L := 1900) 2388 {3739, 3727, 3643, 3583} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1879, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1873, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1831, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1801, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2389) 2999 {4723, 4663, 4603, 4567} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2341, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2311, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2293, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg17_2 : ∀ n : ℕ, 1700 ≤ n → n < 3000 → Supply (-17) n 2 := by
  refine band (L := 1700) 2059 {3257, 3221, 3209, 3089} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1637, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1619, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1613, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1553, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2060) 2531 {3989, 3929, 3881, 3797} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2003, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1973, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1949, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1907, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2532) 2999 {4937, 4877, 4817, 4649} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2417, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2333, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg15_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (-15) n 2 := by
  refine band (L := 1600) 1975 {3119, 3083, 2971, 2963} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1567, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1549, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1493, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1489, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1976) 2492 {3931, 3851, 3847, 3739} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1973, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1933, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1931, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1877, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2493) 2999 {4931, 4919, 4903, 4831} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg13_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (-13) n 2 := by
  refine band (L := 1600) 1968 {3181, 3121, 3049, 2953} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1597, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1567, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1531, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1483, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1969) 2472 {3889, 3853, 3733, 3709} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1951, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1933, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1873, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1861, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2473) 2999 {4861, 4729, 4561, 4549} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2437, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2287, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2281, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg11_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (-11) n 2 := by
  refine band (L := 1600) 1807 {3011, 2963, 2843, 2711} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1511, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1487, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1427, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1361, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1808) 2127 {3407, 3323, 3203, 3191} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1709, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1667, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1607, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1601, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2128) 2567 {4211, 4127, 3947, 3851} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2111, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1979, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1931, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2568) 2999 {5087, 5051, 4943, 4871} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2549, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2531, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2441, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg9_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (-9) n 2 := by
  refine band (L := 1600) 1979 {3109, 3089, 3037, 2969} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1559, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1549, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1523, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1489, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1980) 2512 {3889, 3853, 3793, 3769} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1949, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1931, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1901, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1889, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2513) 2999 {4937, 4909, 4813, 4789} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2411, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg7_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (-7) n 2 := by
  refine band (L := 1600) 1924 {3187, 3079, 2971, 2887} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1597, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1543, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1489, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1925) 2372 {3739, 3727, 3571, 3559} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1873, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1867, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1789, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1783, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2373) 2732 {4567, 4219, 4159, 4099} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2287, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2113, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2083, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2053, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2733) 2999 {5431, 5419, 5407, 5347} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2719, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2713, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2707, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2677, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg5_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (-5) n 2 := by
  refine band (L := 1600) 1971 {3137, 3041, 2969, 2957} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1571, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1523, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1487, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1481, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1972) 2307 {3821, 3797, 3617, 3461} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1913, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1901, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1811, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1733, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2308) 2835 {4481, 4421, 4409, 4253} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2243, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2213, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2207, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2836) 2999 {5573, 5501, 5477, 5417} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2789, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2753, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2741, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2711, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg3_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (-3) n 2 := by
  refine band (L := 1600) 2012 {3191, 3163, 3083, 3019} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1597, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1583, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1543, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1511, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2013) 2575 {4019, 4003, 3943, 3863} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2011, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2003, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1973, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1933, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2576) 2999 {5099, 5059, 5039, 5003} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2551, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2531, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2521, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2503, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg1_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (-1) n 2 := by
  refine band (L := 1600) 1864 {3061, 2917, 2857, 2797} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1531, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1429, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1865) 2144 {3517, 3313, 3253, 3217} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1759, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1657, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1627, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1609, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2145) 2704 {4273, 4261, 4177, 4057} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2137, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2131, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2089, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2029, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2705) 2999 {5233, 5113, 5101, 5077} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2617, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2557, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2551, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2539, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos1_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (1) n 2 := by
  refine band (L := 1600) 1999 {3167, 3119, 3023, 2999} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1583, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1559, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1511, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1499, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2000) 2519 {3947, 3863, 3803, 3779} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1973, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1931, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1901, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1889, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2520) 2999 {4919, 4799, 4787, 4703} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2393, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2351, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos3_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (3) n 2 := by
  refine band (L := 1600) 2072 {3169, 3137, 3121, 3109} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1583, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1567, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1559, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1553, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2073) 2659 {4129, 4057, 4001, 3989} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2027, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1999, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1993, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2660) 2999 {5297, 5237, 5189, 5101} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2647, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2617, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2593, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2549, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos5_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (5) n 2 := by
  refine band (L := 1600) 1900 {3163, 3067, 2971, 2851} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1579, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1531, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1483, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1901) 2388 {3739, 3727, 3607, 3583} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1867, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1861, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1801, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1789, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2389) 2999 {4759, 4591, 4567, 4507} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2377, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2293, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2281, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2251, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos7_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (7) n 2 := by
  refine band (L := 1600) 1835 {2969, 2909, 2861, 2753} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1481, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1451, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1427, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1373, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1836) 2139 {3581, 3449, 3221, 3209} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1787, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1721, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1607, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1601, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2140) 2667 {4229, 4133, 4013, 4001} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2111, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2003, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1997, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2668) 2999 {5333, 5273, 5189, 4889} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2663, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2633, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2591, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2441, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos9_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (9) n 2 := by
  refine band (L := 1600) 1951 {3203, 3167, 2971, 2927} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1597, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1579, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1481, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1952) 2447 {3907, 3823, 3767, 3671} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1949, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1907, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1879, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1831, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2448) 2999 {4831, 4787, 4751, 4723} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2411, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2357, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos11_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (11) n 2 := by
  refine band (L := 1600) 1944 {3169, 3109, 2953, 2917} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1579, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1549, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1471, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1453, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1945) 2448 {3877, 3769, 3733, 3673} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1933, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1879, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1861, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1831, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2449) 2999 {4789, 4597, 4549, 4513} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2293, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2269, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2251, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos13_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (13) n 2 := by
  refine band (L := 1600) 1919 {3119, 3011, 2999, 2879} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1553, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1499, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1493, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1433, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 1920) 2231 {3767, 3659, 3407, 3347} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1877, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1823, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1697, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1667, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2232) 2727 {4271, 4211, 4139, 4091} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2099, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2728) 2999 {5399, 5387, 5279, 5231} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2687, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2633, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2609, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos15_2 : ∀ n : ℕ, 1600 ≤ n → n < 3000 → Supply (15) n 2 := by
  refine band (L := 1600) 2040 {3209, 3181, 3121, 3061} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1597, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1583, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1553, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1523, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2041) 2680 {4093, 4073, 4049, 4021} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2029, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2017, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2003, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2681) 2999 {5333, 5309, 5281, 5233} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2659, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2647, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2633, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2609, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos17_2 : ∀ n : ℕ, 1700 ≤ n → n < 3000 → Supply (17) n 2 := by
  refine band (L := 1700) 2172 {3343, 3331, 3271, 3259} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1663, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1657, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1627, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1621, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2173) 2668 {4339, 4243, 4051, 4003} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2161, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2113, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2017, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1993, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2669) 2999 {5119, 5059, 5023, 4951} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2551, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2521, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2503, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos19_2 : ∀ n : ℕ, 1900 ≤ n → n < 3000 → Supply (19) n 2 := by
  refine band (L := 1900) 2307 {3797, 3761, 3593, 3461} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨1889, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1871, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1787, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨1721, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2308) 2771 {4493, 4241, 4217, 4157} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2237, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2111, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2099, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2772) 2999 {5501, 5477, 5441, 5417} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2741, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2729, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2711, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2699, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos21_2 : ∀ n : ℕ, 2100 ≤ n → n < 3000 → Supply (21) n 2 := by
  refine band (L := 2100) 2719 {4159, 4127, 4099, 4079} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2053, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2029, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2720) 2999 {5443, 5419, 5407, 5399} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2711, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2699, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2689, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos23_2 : ∀ n : ℕ, 2300 ≤ n → n < 3000 → Supply (23) n 2 := by
  refine band (L := 2300) 2800 {4597, 4561, 4297, 4201} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2287, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2269, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2137, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2089, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2801) 2999 {5557, 5521, 5449, 5437} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2767, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2749, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2713, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2707, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos25_2 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (25) n 2 := by
  refine band (L := 2500) 2999 {4943, 4919, 4871, 4787} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2381, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos27_2 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → Supply (27) n 2 := by
  refine band (L := 2700) 2999 {5413, 5393, 5381, 5261} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2683, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2677, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2617, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos29_2 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → Supply (29) n 2 := by
  refine band (L := 2900) 2999 {5743, 5623, 5563, 5527} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨2857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2797, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2767, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2749, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg29_3 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → Supply (-29) n 3 := by
  refine band (L := 2900) 2999 {5693, 5657, 5573, 5477, 5393} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2861, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2843, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2801, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2753, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2711, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg27_3 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → Supply (-27) n 3 := by
  refine band (L := 2700) 2999 {5351, 5347, 5087, 5059, 5051} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2689, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2687, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2557, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2543, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2539, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg25_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-25) n 3 := by
  refine band (L := 2500) 2999 {4909, 4729, 4657, 4597, 4561} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2377, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2341, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2311, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2293, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg23_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-23) n 3 := by
  refine band (L := 2500) 2999 {4931, 4871, 4799, 4691, 4679} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2411, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2357, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2351, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg21_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-21) n 3 := by
  refine band (L := 2500) 2999 {4933, 4861, 4813, 4801, 4733} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2441, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2417, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2411, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2377, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg19_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-19) n 3 := by
  refine band (L := 2500) 2999 {4759, 4723, 4663, 4603, 4567} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2341, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2311, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2293, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg17_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-17) n 3 := by
  refine band (L := 2500) 2999 {4937, 4877, 4817, 4649, 4517} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2417, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2333, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2267, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg15_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-15) n 3 := by
  refine band (L := 2500) 2999 {4931, 4919, 4903, 4831, 4783} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg13_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-13) n 3 := by
  refine band (L := 2500) 2999 {4933, 4861, 4729, 4561, 4549} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2437, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2287, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2281, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg11_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-11) n 3 := by
  refine band (L := 2500) 2999 {4943, 4871, 4787, 4751, 4703} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2441, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2381, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2357, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg9_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-9) n 3 := by
  refine band (L := 2500) 2999 {4937, 4909, 4813, 4789, 4733} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2411, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg7_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-7) n 3 := by
  refine band (L := 2500) 2732 {4759, 4567, 4219, 4159, 4099} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2383, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2287, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2113, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2083, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2053, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2733) 2999 {5431, 5419, 5407, 5347, 5227} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2719, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2713, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2707, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2677, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2617, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg5_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-5) n 3 := by
  refine band (L := 2500) 2999 {4889, 4877, 4817, 4793, 4673} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2441, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2411, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2339, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg3_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-3) n 3 := by
  refine band (L := 2500) 2999 {4951, 4943, 4931, 4871, 4831} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2437, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2417, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem neg1_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (-1) n 3 := by
  refine band (L := 2500) 2904 {4933, 4621, 4561, 4441, 4357} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2311, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2281, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2221, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2179, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2905) 2999 {5701, 5581, 5437, 5413, 5233} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2851, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2791, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2719, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2707, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2617, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos1_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (1) n 3 := by
  refine band (L := 2500) 2999 {4919, 4799, 4787, 4703, 4679} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2393, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2351, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2339, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos3_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (3) n 3 := by
  refine band (L := 2500) 2999 {4957, 4937, 4877, 4801, 4789} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2437, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2393, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos5_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (5) n 3 := by
  refine band (L := 2500) 2999 {4951, 4783, 4759, 4591, 4567} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2377, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2293, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2281, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos7_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (7) n 3 := by
  refine band (L := 2500) 2995 {4889, 4793, 4721, 4673, 4493} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2441, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2393, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2357, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2333, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2243, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  refine band (L := 2996) 2999 {5861, 5813, 5801, 5693, 5393} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2927, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2903, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2897, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2843, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos9_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (9) n 3 := by
  refine band (L := 2500) 2999 {4943, 4903, 4831, 4787, 4751} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2411, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos11_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (11) n 3 := by
  refine band (L := 2500) 2999 {4957, 4789, 4597, 4549, 4513} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2293, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2269, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2251, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos13_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (13) n 3 := by
  refine band (L := 2500) 2999 {4967, 4931, 4799, 4691, 4679} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2393, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2339, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2333, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos15_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (15) n 3 := by
  refine band (L := 2500) 2999 {4969, 4933, 4909, 4889, 4861} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2437, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos17_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (17) n 3 := by
  refine band (L := 2500) 2999 {4951, 4783, 4759, 4639, 4603} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2383, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2371, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2311, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2293, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos19_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (19) n 3 := by
  refine band (L := 2500) 2999 {4973, 4937, 4817, 4733, 4721} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2477, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2399, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2357, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2351, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos21_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (21) n 3 := by
  refine band (L := 2500) 2999 {4967, 4903, 4799, 4787, 4783} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2441, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2383, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2381, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos23_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (23) n 3 := by
  refine band (L := 2500) 2999 {4969, 4957, 4801, 4789, 4597} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2473, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2467, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2389, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2383, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2287, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos25_3 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → Supply (25) n 3 := by
  refine band (L := 2500) 2999 {4943, 4919, 4871, 4787, 4703} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2459, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2447, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2423, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2381, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2339, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos27_3 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → Supply (27) n 3 := by
  refine band (L := 2700) 2999 {5413, 5393, 5381, 5261, 5209} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2693, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2683, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2677, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2617, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2591, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

private theorem pos29_3 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → Supply (29) n 3 := by
  refine band (L := 2900) 2999 {5743, 5623, 5563, 5527, 5443} (by decide) (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2857, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2797, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2767, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2749, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · exact ⟨2707, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
  ) ?_
  intros
  omega

/-- The exact polynomial exclusion budget at the reduced half-integral cutoff,
for every allowed numerator and every degree below 3000. -/
theorem supply {a : ℤ} {n d : ℕ} (ha : ¬(2 : ℤ) ∣ a)
    (habs : 100 * a.natAbs ≤ n) (hd : 100 * (d + 2)^2 ≤ n) (hn : n < 3000) :
    Supply a n d := by
  have hsmall : d ≤ 3 := by
    by_contra h
    have hpow := Nat.pow_le_pow_left (by omega : 6 ≤ d + 2) 2
    omega
  have hlow : -(29 : ℤ) ≤ a := by omega
  have hhigh : a ≤ 29 := by omega
  have ha' : a = (-29) ∨ a = (-27) ∨ a = (-25) ∨ a = (-23) ∨ a = (-21) ∨ a = (-19) ∨ a = (-17) ∨ a = (-15) ∨ a = (-13) ∨ a = (-11) ∨ a = (-9) ∨ a = (-7) ∨ a = (-5) ∨ a = (-3) ∨ a = (-1) ∨ a = (1) ∨ a = (3) ∨ a = (5) ∨ a = (7) ∨ a = (9) ∨ a = (11) ∨ a = (13) ∨ a = (15) ∨ a = (17) ∨ a = (19) ∨ a = (21) ∨ a = (23) ∨ a = (25) ∨ a = (27) ∨ a = (29) := by omega
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
  · rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact neg29_0 n (by norm_num at habs; omega) hn
    · exact neg27_0 n (by norm_num at habs; omega) hn
    · exact neg25_0 n (by norm_num at habs; omega) hn
    · exact neg23_0 n (by norm_num at habs; omega) hn
    · exact neg21_0 n (by norm_num at habs; omega) hn
    · exact neg19_0 n (by norm_num at habs; omega) hn
    · exact neg17_0 n (by norm_num at habs; omega) hn
    · exact neg15_0 n (by norm_num at habs; omega) hn
    · exact neg13_0 n (by norm_num at habs; omega) hn
    · exact neg11_0 n (by norm_num at habs; omega) hn
    · exact neg9_0 n (by norm_num at habs; omega) hn
    · exact neg7_0 n (by norm_num at habs; omega) hn
    · exact neg5_0 n (by norm_num at habs; omega) hn
    · exact neg3_0 n (by norm_num at habs; omega) hn
    · exact neg1_0 n (by norm_num at habs; omega) hn
    · exact pos1_0 n (by norm_num at habs; omega) hn
    · exact pos3_0 n (by norm_num at habs; omega) hn
    · exact pos5_0 n (by norm_num at habs; omega) hn
    · exact pos7_0 n (by norm_num at habs; omega) hn
    · exact pos9_0 n (by norm_num at habs; omega) hn
    · exact pos11_0 n (by norm_num at habs; omega) hn
    · exact pos13_0 n (by norm_num at habs; omega) hn
    · exact pos15_0 n (by norm_num at habs; omega) hn
    · exact pos17_0 n (by norm_num at habs; omega) hn
    · exact pos19_0 n (by norm_num at habs; omega) hn
    · exact pos21_0 n (by norm_num at habs; omega) hn
    · exact pos23_0 n (by norm_num at habs; omega) hn
    · exact pos25_0 n (by norm_num at habs; omega) hn
    · exact pos27_0 n (by norm_num at habs; omega) hn
    · exact pos29_0 n (by norm_num at habs; omega) hn
  · rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact neg29_1 n (by norm_num at habs; omega) hn
    · exact neg27_1 n (by norm_num at habs; omega) hn
    · exact neg25_1 n (by norm_num at habs; omega) hn
    · exact neg23_1 n (by norm_num at habs; omega) hn
    · exact neg21_1 n (by norm_num at habs; omega) hn
    · exact neg19_1 n (by norm_num at habs; omega) hn
    · exact neg17_1 n (by norm_num at habs; omega) hn
    · exact neg15_1 n (by norm_num at habs; omega) hn
    · exact neg13_1 n (by norm_num at habs; omega) hn
    · exact neg11_1 n (by norm_num at habs; omega) hn
    · exact neg9_1 n (by norm_num at habs; omega) hn
    · exact neg7_1 n (by norm_num at habs; omega) hn
    · exact neg5_1 n (by norm_num at habs; omega) hn
    · exact neg3_1 n (by norm_num at habs; omega) hn
    · exact neg1_1 n (by norm_num at habs; omega) hn
    · exact pos1_1 n (by norm_num at habs; omega) hn
    · exact pos3_1 n (by norm_num at habs; omega) hn
    · exact pos5_1 n (by norm_num at habs; omega) hn
    · exact pos7_1 n (by norm_num at habs; omega) hn
    · exact pos9_1 n (by norm_num at habs; omega) hn
    · exact pos11_1 n (by norm_num at habs; omega) hn
    · exact pos13_1 n (by norm_num at habs; omega) hn
    · exact pos15_1 n (by norm_num at habs; omega) hn
    · exact pos17_1 n (by norm_num at habs; omega) hn
    · exact pos19_1 n (by norm_num at habs; omega) hn
    · exact pos21_1 n (by norm_num at habs; omega) hn
    · exact pos23_1 n (by norm_num at habs; omega) hn
    · exact pos25_1 n (by norm_num at habs; omega) hn
    · exact pos27_1 n (by norm_num at habs; omega) hn
    · exact pos29_1 n (by norm_num at habs; omega) hn
  · rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact neg29_2 n (by norm_num at habs; omega) hn
    · exact neg27_2 n (by norm_num at habs; omega) hn
    · exact neg25_2 n (by norm_num at habs; omega) hn
    · exact neg23_2 n (by norm_num at habs; omega) hn
    · exact neg21_2 n (by norm_num at habs; omega) hn
    · exact neg19_2 n (by norm_num at habs; omega) hn
    · exact neg17_2 n (by norm_num at habs; omega) hn
    · exact neg15_2 n (by norm_num at habs; omega) hn
    · exact neg13_2 n (by norm_num at habs; omega) hn
    · exact neg11_2 n (by norm_num at habs; omega) hn
    · exact neg9_2 n (by norm_num at habs; omega) hn
    · exact neg7_2 n (by norm_num at habs; omega) hn
    · exact neg5_2 n (by norm_num at habs; omega) hn
    · exact neg3_2 n (by norm_num at habs; omega) hn
    · exact neg1_2 n (by norm_num at habs; omega) hn
    · exact pos1_2 n (by norm_num at habs; omega) hn
    · exact pos3_2 n (by norm_num at habs; omega) hn
    · exact pos5_2 n (by norm_num at habs; omega) hn
    · exact pos7_2 n (by norm_num at habs; omega) hn
    · exact pos9_2 n (by norm_num at habs; omega) hn
    · exact pos11_2 n (by norm_num at habs; omega) hn
    · exact pos13_2 n (by norm_num at habs; omega) hn
    · exact pos15_2 n (by norm_num at habs; omega) hn
    · exact pos17_2 n (by norm_num at habs; omega) hn
    · exact pos19_2 n (by norm_num at habs; omega) hn
    · exact pos21_2 n (by norm_num at habs; omega) hn
    · exact pos23_2 n (by norm_num at habs; omega) hn
    · exact pos25_2 n (by norm_num at habs; omega) hn
    · exact pos27_2 n (by norm_num at habs; omega) hn
    · exact pos29_2 n (by norm_num at habs; omega) hn
  · rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact neg29_3 n (by norm_num at habs; omega) hn
    · exact neg27_3 n (by norm_num at habs; omega) hn
    · exact neg25_3 n (by norm_num at habs; omega) hn
    · exact neg23_3 n (by norm_num at habs; omega) hn
    · exact neg21_3 n (by norm_num at habs; omega) hn
    · exact neg19_3 n (by norm_num at habs; omega) hn
    · exact neg17_3 n (by norm_num at habs; omega) hn
    · exact neg15_3 n (by norm_num at habs; omega) hn
    · exact neg13_3 n (by norm_num at habs; omega) hn
    · exact neg11_3 n (by norm_num at habs; omega) hn
    · exact neg9_3 n (by norm_num at habs; omega) hn
    · exact neg7_3 n (by norm_num at habs; omega) hn
    · exact neg5_3 n (by norm_num at habs; omega) hn
    · exact neg3_3 n (by norm_num at habs; omega) hn
    · exact neg1_3 n (by norm_num at habs; omega) hn
    · exact pos1_3 n (by norm_num at habs; omega) hn
    · exact pos3_3 n (by norm_num at habs; omega) hn
    · exact pos5_3 n (by norm_num at habs; omega) hn
    · exact pos7_3 n (by norm_num at habs; omega) hn
    · exact pos9_3 n (by norm_num at habs; omega) hn
    · exact pos11_3 n (by norm_num at habs; omega) hn
    · exact pos13_3 n (by norm_num at habs; omega) hn
    · exact pos15_3 n (by norm_num at habs; omega) hn
    · exact pos17_3 n (by norm_num at habs; omega) hn
    · exact pos19_3 n (by norm_num at habs; omega) hn
    · exact pos21_3 n (by norm_num at habs; omega) hn
    · exact pos23_3 n (by norm_num at habs; omega) hn
    · exact pos25_3 n (by norm_num at habs; omega) hn
    · exact pos27_3 n (by norm_num at habs; omega) hn
    · exact pos29_3 n (by norm_num at habs; omega) hn

end TaylorGalois.Primes.HalfPolynomial
