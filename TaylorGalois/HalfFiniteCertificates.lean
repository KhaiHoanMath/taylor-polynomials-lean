import Mathlib.Tactic.NormNum.Prime

/-!
# Finite certificates for shifted half-integral rows

For every odd numerator with `100 * |a| ≤ n` and `100 ≤ n < 3000`,
a prime above `3*n/2` gives a coprime interior index. The 45,000 pairs
of numerator and degree are covered by 130 prime-pair bands and twelve
singletons. Two-prime bands separately supply irreducibility. All
primality and arithmetic certificates are checked by Lean's kernel.
-/

namespace TaylorGalois.Primes.HalfFinite

/-- One prime producing an interior inertia index coprime to the degree. -/
def CoprimeIndex (a : ℤ) (n : ℕ) : Prop :=
  ∃ p j : ℕ, p.Prime ∧ 3 * n < 2 * p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧
    j.Coprime n ∧ a + 2 * (j : ℤ) = p

private theorem band {a : ℤ} {L : ℕ} (j p U : ℕ)
    (hj : j.Prime) (hp : p.Prime) (he : a + 2 * (j : ℤ) = p)
    (hL : j + 2 ≤ L) (hU : U < 2 * j) (hP : 3 * U < 2 * p)
    (rest : ∀ n : ℕ, U + 1 ≤ n → n < 3000 → CoprimeIndex a n) :
    ∀ n : ℕ, L ≤ n → n < 3000 → CoprimeIndex a n := by
  intro n hn htop
  by_cases hu : n ≤ U
  · refine ⟨p, j, hp, by omega, hj.two_le, by omega, ?_, he⟩
    apply hj.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega : n ≠ 0) hd (by omega : n < 2 * j)
    omega
  exact rest n (by omega) htop

private theorem single {a : ℤ} (L j p : ℕ)
    (hp : p.Prime) (he : a + 2 * (j : ℤ) = p)
    (hL : j + 2 ≤ L) (hJ : 2 ≤ j) (hP : 3 * L < 2 * p) (hc : j.Coprime L)
    (rest : ∀ n : ℕ, L + 1 ≤ n → n < 3000 → CoprimeIndex a n) :
    ∀ n : ℕ, L ≤ n → n < 3000 → CoprimeIndex a n := by
  intro n hn htop
  by_cases heq : n = L
  · subst n
    exact ⟨p, j, hp, hP, hJ, hL, hc, he⟩
  exact rest n (by omega) htop

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem neg29 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → CoprimeIndex (-29) n := by
  refine band 2861 5693 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg27 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → CoprimeIndex (-27) n := by
  refine band 2689 5351 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg25 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → CoprimeIndex (-25) n := by
  refine band 2467 4909 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg23 : ∀ n : ℕ, 2300 ≤ n → n < 3000 → CoprimeIndex (-23) n := by
  refine band 2273 4523 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg21 : ∀ n : ℕ, 2100 ≤ n → n < 3000 → CoprimeIndex (-21) n := by
  refine band 2089 4157 2771 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2749 5477 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg19 : ∀ n : ℕ, 1900 ≤ n → n < 3000 → CoprimeIndex (-19) n := by
  refine band 1879 3739 2492 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2389 4759 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg17 : ∀ n : ℕ, 1700 ≤ n → n < 3000 → CoprimeIndex (-17) n := by
  refine band 1637 3257 2171 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2153 4289 2859 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2843 5669 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg15 : ∀ n : ℕ, 1500 ≤ n → n < 3000 → CoprimeIndex (-15) n := by
  refine band 1493 2971 1980 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1979 3943 2628 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2621 5227 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg13 : ∀ n : ℕ, 1300 ≤ n → n < 3000 → CoprimeIndex (-13) n := by
  refine band 1201 2389 1592 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1567 3121 2080 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2053 4093 2728 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2713 5413 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg11 : ∀ n : ℕ, 1100 ≤ n → n < 3000 → CoprimeIndex (-11) n := by
  refine band 1061 2111 1407 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1361 2711 1807 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1709 3407 2271 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2267 4523 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg9 : ∀ n : ℕ, 900 ≤ n → n < 3000 → CoprimeIndex (-9) n := by
  refine band 881 1753 1168 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1153 2297 1531 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1523 3037 2024 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2011 4013 2675 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2671 5333 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg7 : ∀ n : ℕ, 700 ≤ n → n < 3000 → CoprimeIndex (-7) n := by
  refine band 643 1279 852 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 787 1567 1044 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1009 2011 1340 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1327 2647 1764 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1759 3511 2340 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2287 4567 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg5 : ∀ n : ℕ, 500 ≤ n → n < 3000 → CoprimeIndex (-5) n := by
  refine band 491 977 651 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 647 1289 859 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 857 1709 1139 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1109 2213 1475 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1451 2897 1931 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1913 3821 2547 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2543 5081 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg3 : ∀ n : ℕ, 300 ≤ n → n < 3000 → CoprimeIndex (-3) n := by
  refine band 283 563 375 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 373 743 495 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 487 971 647 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 643 1283 855 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 811 1619 1079 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1051 2099 1399 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1367 2731 1820 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1787 3571 2380 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2377 4751 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem neg1 : ∀ n : ℕ, 100 ≤ n → n < 3000 → CoprimeIndex (-1) n := by
  refine band 97 193 128 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine single 129 100 199 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 130 99 197 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 131 99 197 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 132 115 229 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 133 106 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 134 115 229 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 135 106 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 136 115 229 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 137 106 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 138 121 241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 139 106 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine single 140 117 233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) ?_
  refine band 139 277 184 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 157 313 208 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 199 397 264 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 229 457 304 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 271 541 360 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 337 673 448 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 439 877 584 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 577 1153 768 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 727 1453 968 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 967 1933 1288 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1279 2557 1704 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1657 3313 2208 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2179 4357 2904 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2851 5701 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos1 : ∀ n : ℕ, 100 ≤ n → n < 3000 → CoprimeIndex (1) n := by
  refine band 89 179 119 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 113 227 151 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 131 263 175 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 173 347 231 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 191 383 255 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 251 503 335 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 293 587 391 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 359 719 479 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 443 887 591 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 509 1019 679 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 659 1319 879 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 809 1619 1079 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1049 2099 1399 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1289 2579 1719 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1601 3203 2135 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2129 4259 2839 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2819 5639 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos3 : ∀ n : ℕ, 300 ≤ n → n < 3000 → CoprimeIndex (3) n := by
  refine band 283 569 379 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 353 709 472 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 467 937 624 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 617 1237 824 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 809 1621 1080 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1069 2141 1427 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1399 2801 1867 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1847 3697 2464 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2437 4877 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos5 : ∀ n : ℕ, 500 ≤ n → n < 3000 → CoprimeIndex (5) n := by
  refine band 457 919 612 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 541 1087 724 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 709 1423 948 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 937 1879 1252 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1249 2503 1668 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1663 3331 2220 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2179 4363 2908 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2887 5779 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos7 : ∀ n : ℕ, 700 ≤ n → n < 3000 → CoprimeIndex (7) n := by
  refine band 683 1373 915 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 863 1733 1155 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1151 2309 1539 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1481 2969 1979 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1913 3833 2555 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2441 4889 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos9 : ∀ n : ℕ, 900 ≤ n → n < 3000 → CoprimeIndex (9) n := by
  refine band 887 1783 1188 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1187 2383 1588 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1579 3167 2111 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1999 4007 2671 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2657 5323 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos11 : ∀ n : ℕ, 1100 ≤ n → n < 3000 → CoprimeIndex (11) n := by
  refine band 1063 2137 1424 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1423 2857 1904 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1879 3769 2512 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2473 4957 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos13 : ∀ n : ℕ, 1300 ≤ n → n < 3000 → CoprimeIndex (13) n := by
  refine band 1289 2591 1727 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1697 3407 2271 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2267 4547 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos15 : ∀ n : ℕ, 1500 ≤ n → n < 3000 → CoprimeIndex (15) n := by
  refine band 1493 3001 2000 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 1999 4013 2675 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2659 5333 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos17 : ∀ n : ℕ, 1700 ≤ n → n < 3000 → CoprimeIndex (17) n := by
  refine band 1663 3343 2228 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2203 4423 2948 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2917 5851 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos19 : ∀ n : ℕ, 1900 ≤ n → n < 3000 → CoprimeIndex (19) n := by
  refine band 1889 3797 2531 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2477 4973 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos21 : ∀ n : ℕ, 2100 ≤ n → n < 3000 → CoprimeIndex (21) n := by
  refine band 2069 4159 2772 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine band 2753 5527 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos23 : ∀ n : ℕ, 2300 ≤ n → n < 3000 → CoprimeIndex (23) n := by
  refine band 2287 4597 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos25 : ∀ n : ℕ, 2500 ≤ n → n < 3000 → CoprimeIndex (25) n := by
  refine band 2459 4943 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos27 : ∀ n : ℕ, 2700 ≤ n → n < 3000 → CoprimeIndex (27) n := by
  refine band 2693 5413 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

private theorem pos29 : ∀ n : ℕ, 2900 ≤ n → n < 3000 → CoprimeIndex (29) n := by
  refine band 2857 5743 2999 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

/-- The coprime-index certificate on the entire finite range. -/
theorem coprime_index {a : ℤ} {n : ℕ} (ha : ¬(2 : ℤ) ∣ a)
    (hn : 100 ≤ n) (hu : n < 3000) (habs : 100 * a.natAbs ≤ n) : CoprimeIndex a n := by
  have hcases : a = (-29) ∨ a = (-27) ∨ a = (-25) ∨ a = (-23) ∨ a = (-21) ∨ a = (-19) ∨ a = (-17) ∨ a = (-15) ∨ a = (-13) ∨ a = (-11) ∨ a = (-9) ∨ a = (-7) ∨ a = (-5) ∨ a = (-3) ∨ a = (-1) ∨ a = (1) ∨ a = (3) ∨ a = (5) ∨ a = (7) ∨ a = (9) ∨ a = (11) ∨ a = (13) ∨ a = (15) ∨ a = (17) ∨ a = (19) ∨ a = (21) ∨ a = (23) ∨ a = (25) ∨ a = (27) ∨ a = (29) := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact neg29 n (by norm_num at habs; omega) hu
  · exact neg27 n (by norm_num at habs; omega) hu
  · exact neg25 n (by norm_num at habs; omega) hu
  · exact neg23 n (by norm_num at habs; omega) hu
  · exact neg21 n (by norm_num at habs; omega) hu
  · exact neg19 n (by norm_num at habs; omega) hu
  · exact neg17 n (by norm_num at habs; omega) hu
  · exact neg15 n (by norm_num at habs; omega) hu
  · exact neg13 n (by norm_num at habs; omega) hu
  · exact neg11 n (by norm_num at habs; omega) hu
  · exact neg9 n (by norm_num at habs; omega) hu
  · exact neg7 n (by norm_num at habs; omega) hu
  · exact neg5 n (by norm_num at habs; omega) hu
  · exact neg3 n (by norm_num at habs; omega) hu
  · exact neg1 n (by norm_num at habs; omega) hu
  · exact pos1 n (by norm_num at habs; omega) hu
  · exact pos3 n (by norm_num at habs; omega) hu
  · exact pos5 n (by norm_num at habs; omega) hu
  · exact pos7 n (by norm_num at habs; omega) hu
  · exact pos9 n (by norm_num at habs; omega) hu
  · exact pos11 n (by norm_num at habs; omega) hu
  · exact pos13 n (by norm_num at habs; omega) hu
  · exact pos15 n (by norm_num at habs; omega) hu
  · exact pos17 n (by norm_num at habs; omega) hu
  · exact pos19 n (by norm_num at habs; omega) hu
  · exact pos21 n (by norm_num at habs; omega) hu
  · exact pos23 n (by norm_num at habs; omega) hu
  · exact pos25 n (by norm_num at habs; omega) hu
  · exact pos27 n (by norm_num at habs; omega) hu
  · exact pos29 n (by norm_num at habs; omega) hu

/-- Two distinct primes in a window valid for every allowed numerator. -/
def TwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 3 * n < 2 * p ∧
    100 * q + 1000 ≤ 199 * n

private theorem pair_band {L : ℕ} (p q U : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hP : 3 * U < 2 * p) (hQ : 100 * q + 1000 ≤ 199 * L)
    (rest : ∀ n : ℕ, U + 1 ≤ n → n < 3000 → TwoPrimes n) :
    ∀ n : ℕ, L ≤ n → n < 3000 → TwoPrimes n := by
  intro n hn htop
  by_cases hu : n ≤ U
  · exact ⟨p, q, hp, hq, hpq, by omega, by omega⟩
  exact rest n (by omega) htop

/-- The two-prime certificate on the entire finite range. -/
theorem two_primes : ∀ n : ℕ, 100 ≤ n → n < 3000 → TwoPrimes n := by
  refine pair_band 179 181 119 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 223 227 148 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 281 283 187 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 353 359 235 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 449 457 299 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 577 587 384 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 743 751 495 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 971 977 647 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 1277 1279 851 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 1667 1669 1111 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 2161 2179 1440 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 2851 2857 1900 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 3767 3769 2511 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine pair_band 4973 4987 2999 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) ?_
  intros
  omega

end TaylorGalois.Primes.HalfFinite
