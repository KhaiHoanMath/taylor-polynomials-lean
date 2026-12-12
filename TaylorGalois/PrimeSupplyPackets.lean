import TaylorGalois.CatalanPackets

/-!
# Additional finite packets for the Catalan sections

Each pair supplies primes of both odd residue classes modulo four and
coprime half-indices. Repeating the second prime gives the third entry
in `HasPacket`. All primality and endpoint claims are checked in Lean.
-/

namespace TaylorGalois.Catalan

private def PairRow (a b p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ b + 1 < p ∧ b + 1 < q ∧ 3 * p ≤ 4 * a ∧ 3 * q ≤ 4 * a ∧
  p % 4 = 1 ∧ q % 4 = 3 ∧ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = 1

private theorem extend {a : ℕ} (b p q : ℕ) (row : PairRow a b p q)
    (rest : ∀ n : ℕ, b + 1 ≤ n → n ≤ 10000000 → HasPacket n) :
    ∀ n : ℕ, a ≤ n → n ≤ 10000000 → HasPacket n := by
  intro n hlo hlast
  by_cases h : b + 1 ≤ n
  · exact rest n h hlast
  obtain ⟨hp, hq, hpl, hql, hpu, hqu, h1, h3, hg⟩ := row
  have hw : InWindow n q := ⟨hq, by omega, by omega⟩
  exact ⟨p, q, q, ⟨hp, by omega, by omega⟩, hw, hw, h1, h3, by rw [hg, Nat.gcd_one_left]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem packets_extra : ∀ n : ℕ, 17326 ≤ n → n ≤ 10000000 → HasPacket n := by
  refine extend (a := 17326) 23079 23081 23099 (by norm_num [PairRow]) ?_
  refine extend (a := 23080) 30761 30773 30763 (by norm_num [PairRow]) ?_
  refine extend (a := 30762) 40971 40973 41011 (by norm_num [PairRow]) ?_
  refine extend (a := 40972) 54621 54629 54623 (by norm_num [PairRow]) ?_
  refine extend (a := 54622) 72795 72797 72823 (by norm_num [PairRow]) ?_
  refine extend (a := 72796) 96999 97001 97039 (by norm_num [PairRow]) ?_
  refine extend (a := 97000) 129285 129313 129287 (by norm_num [PairRow]) ?_
  refine extend (a := 129286) 172349 172373 172351 (by norm_num [PairRow]) ?_
  refine extend (a := 172350) 229779 229781 229799 (by norm_num [PairRow]) ?_
  refine extend (a := 229780) 306347 306349 306359 (by norm_num [PairRow]) ?_
  refine extend (a := 306348) 408429 408437 408431 (by norm_num [PairRow]) ?_
  refine extend (a := 408430) 544515 544517 544543 (by norm_num [PairRow]) ?_
  refine extend (a := 544516) 725991 725993 726007 (by norm_num [PairRow]) ?_
  refine extend (a := 725992) 967959 967961 967979 (by norm_num [PairRow]) ?_
  refine extend (a := 967960) 1290591 1290593 1290607 (by norm_num [PairRow]) ?_
  refine extend (a := 1290592) 1720779 1720781 1720787 (by norm_num [PairRow]) ?_
  refine extend (a := 1720780) 2294319 2294321 2294359 (by norm_num [PairRow]) ?_
  refine extend (a := 2294320) 3059051 3059053 3059087 (by norm_num [PairRow]) ?_
  refine extend (a := 3059052) 4078697 4078709 4078699 (by norm_num [PairRow]) ?_
  refine extend (a := 4078698) 5438229 5438233 5438231 (by norm_num [PairRow]) ?_
  refine extend (a := 5438230) 7250919 7250921 7250939 (by norm_num [PairRow]) ?_
  refine extend (a := 7250920) 9667869 9667873 9667871 (by norm_num [PairRow]) ?_
  refine extend (a := 9667870) 12890487 12890489 12890491 (by norm_num [PairRow]) ?_
  intros
  omega

theorem prime_packets_more {n : ℕ} (hl : 33 ≤ n) (hu : n ≤ 10000000) : HasPacket n := by
  by_cases hs : n ≤ 17325
  · exact prime_packets n hl hs
  · exact packets_extra n (by omega) hu

end TaylorGalois.Catalan
