import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-!
# Finite prime packets for the Catalan sections

The 25 packets in §5 cover all degrees from 33 to 17325. Each row is
checked at its endpoints, with arithmetic also certifying primality, the
gcd condition and both odd residue classes modulo four.
-/

namespace TaylorGalois.Catalan

/-- The short interval in the paper, expressed without division. -/
def InWindow (n p : ℕ) : Prop := p.Prime ∧ n+1 < p ∧ 3*p ≤ 4*n

/-- Three entries with repetition allowed, to include the one three-prime row. -/
def HasPacket (n : ℕ) : Prop :=
  ∃ p q r : ℕ, InWindow n p ∧ InWindow n q ∧ InWindow n r ∧
    p % 4 = 1 ∧ q % 4 = 3 ∧
    Nat.gcd (Nat.gcd ((p-1)/2) ((q-1)/2)) ((r-1)/2) = 1

private def Row (a b p q r : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ r.Prime ∧ b+1 < p ∧ b+1 < q ∧ b+1 < r ∧
  3*p ≤ 4*a ∧ 3*q ≤ 4*a ∧ 3*r ≤ 4*a ∧
  p % 4 = 1 ∧ q % 4 = 3 ∧
  Nat.gcd (Nat.gcd ((p-1)/2) ((q-1)/2)) ((r-1)/2) = 1

private theorem cover {a : ℕ} (b p q r : ℕ) (row : Row a b p q r)
    (rest : ∀ n : ℕ, b+1 ≤ n → n ≤ 17325 → HasPacket n) :
    ∀ n : ℕ, a ≤ n → n ≤ 17325 → HasPacket n := by
  intro n hlo hlast
  by_cases h : b+1 ≤ n
  · exact rest n h hlast
  obtain ⟨hp,hq,hr,hpl,hql,hrl,hpu,hqu,hru,h1,h3,hg⟩ := row
  exact ⟨p,q,r,⟨hp,by omega,by omega⟩,⟨hq,by omega,by omega⟩,⟨hr,by omega,by omega⟩,
    h1,h3,hg⟩

set_option maxHeartbeats 2000000 in
theorem prime_packets : ∀ n : ℕ, 33 ≤ n → n ≤ 17325 → HasPacket n := by
  refine cover (a := 33) 39 41 43 43 (by norm_num [Row]) ?_
  refine cover (a := 40) 45 53 47 47 (by norm_num [Row]) ?_
  refine cover (a := 46) 57 61 59 59 (by norm_num [Row]) ?_
  refine cover (a := 58) 69 73 71 71 (by norm_num [Row]) ?_
  refine cover (a := 70) 81 89 83 83 (by norm_num [Row]) ?_
  refine cover (a := 82) 105 109 107 107 (by norm_num [Row]) ?_
  refine cover (a := 106) 135 137 139 139 (by norm_num [Row]) ?_
  refine cover (a := 136) 177 181 179 179 (by norm_num [Row]) ?_
  refine cover (a := 178) 225 229 227 227 (by norm_num [Row]) ?_
  refine cover (a := 226) 281 293 283 283 (by norm_num [Row]) ?_
  refine cover (a := 282) 357 373 359 359 (by norm_num [Row]) ?_
  refine cover (a := 358) 459 461 463 463 (by norm_num [Row]) ?_
  refine cover (a := 460) 597 601 599 599 (by norm_num [Row]) ?_
  refine cover (a := 598) 785 797 787 787 (by norm_num [Row]) ?_
  refine cover (a := 786) 1029 1033 1031 1031 (by norm_num [Row]) ?_
  refine cover (a := 1030) 1365 1373 1367 1367 (by norm_num [Row]) ?_
  refine cover (a := 1366) 1787 1789 1811 1811 (by norm_num [Row]) ?_
  refine cover (a := 1788) 2379 2381 2383 2383 (by norm_num [Row]) ?_
  refine cover (a := 2380) 3165 3169 3167 3167 (by norm_num [Row]) ?_
  refine cover (a := 3166) 4215 4217 4219 4219 (by norm_num [Row]) ?_
  refine cover (a := 4216) 5571 5573 5591 5591 (by norm_num [Row]) ?_
  refine cover (a := 5572) 7347 7349 7351 7351 (by norm_num [Row]) ?_
  refine cover (a := 7348) 9779 9781 9787 9791 (by norm_num [Row]) ?_
  refine cover (a := 9780) 13005 13009 13007 13007 (by norm_num [Row]) ?_
  refine cover (a := 13006) 17325 17333 17327 17327 (by norm_num [Row]) ?_
  intros
  omega

theorem even_cycle_of_packet {n : ℕ} (hn : 33 ≤ n) (h : HasPacket n) :
    ∃ p, InWindow n p ∧ 2 ∣ n - (p-1)/2 ∧
      2 ≤ n - (p-1)/2 ∧ 2*(n - (p-1)/2) < n ∧ n < 3*(n - (p-1)/2) := by
  obtain ⟨p,q,r,hp,hq,_,hp1,hq3,_⟩ := h
  by_cases he : 2 ∣ n
  · refine ⟨p,hp,?_⟩
    obtain ⟨_,_,_⟩ := hp
    omega
  · refine ⟨q,hq,?_⟩
    obtain ⟨_,_,_⟩ := hq
    omega

/-- The short cycle divisibility conclusion for an invariant partition is
impossible for a block size at most a third of `n`. -/
theorem small_block_obstruction {n m : ℕ} (h : HasPacket n) (h₂ : 2 ≤ m)
    (hm : 3*m ≤ n) (hd : m ∣ n)
    (cycles : ∀ p, InWindow n p → m < n - (p-1)/2 → m ∣ n - (p-1)/2) : False := by
  have aux : ∀ p, InWindow n p → m ∣ (p-1)/2 := by
    intro p hp
    have hpu := hp.2.2
    have hcy := cycles p hp (by omega)
    have hx := Nat.dvd_sub hd hcy
    rwa [Nat.sub_sub_self (by omega : (p-1)/2 ≤ n)] at hx
  obtain ⟨p,q,r,hp,hq,hr,_,_,hg⟩ := h
  have hout := Nat.dvd_gcd (Nat.dvd_gcd (aux p hp) (aux q hq)) (aux r hr)
  rw [hg] at hout
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) h₂ hout

end TaylorGalois.Catalan
