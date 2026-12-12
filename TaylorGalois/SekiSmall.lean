import TaylorGalois.SekiIrreducible
import TaylorGalois.SekiValue
import TaylorGalois.SekiLucas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Irreducibility in degrees 1 to 20

Some windows already have sufficient prime product. For the remaining
degrees the value test works with a single small integer argument.
The large primes in these values are checked by Lucas certificates.
-/

namespace TaylorGalois.Catalan.Seki
open TaylorGalois.Primes


private theorem prime1370617 : Nat.Prime 1370617 := by
  refine prime_of_lucas 5 21 [2, 2, 2, 3, 13, 23, 191] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

private theorem prime3483299 : Nat.Prime 3483299 := by
  refine prime_of_lucas 2 22 [2, 7, 13, 19139] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl) <;> norm_num

private theorem prime18439321 : Nat.Prime 18439321 := by
  refine prime_of_lucas 7 25 [2, 2, 2, 3, 5, 37, 4153] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

private theorem prime24671107 : Nat.Prime 24671107 := by
  refine prime_of_lucas 3 25 [2, 3, 3, 1370617] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl) <;>
    first | exact prime1370617 | norm_num

private theorem prime48585209 : Nat.Prime 48585209 := by
  refine prime_of_lucas 3 26 [2, 2, 2, 7, 29, 29917] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

private theorem prime161349798622681 : Nat.Prime 161349798622681 := by
  refine prime_of_lucas 13 48 [2, 2, 2, 3, 3, 5, 347, 503, 563, 4561] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

private theorem prime209679886419643 : Nat.Prime 209679886419643 := by
  refine prime_of_lucas 5 48 [2, 3, 3, 3, 3, 23, 2281, 24671107] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    first | exact prime24671107 | norm_num

private theorem prime15283258571155793 : Nat.Prime 15283258571155793 := by
  refine prime_of_lucas 3 54 [2, 2, 2, 2, 7, 263, 941, 13151, 41927] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

private theorem prime962584617185895061 : Nat.Prime 962584617185895061 := by
  refine prime_of_lucas 2 60 [2, 2, 3, 3, 5, 7, 7, 59, 331, 751, 2447, 3041] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

private theorem prime559193340221762270875661 : Nat.Prime 559193340221762270875661 := by
  refine prime_of_lucas 2 79 [2, 2, 5, 241, 7591, 15283258571155793] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    first | exact prime15283258571155793 | norm_num

private theorem prime20396957676072666501861413 : Nat.Prime 20396957676072666501861413 := by
  refine prime_of_lucas 2 85 [2, 2, 7, 13, 17, 1567, 13037, 161349798622681] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    first | exact prime161349798622681 | norm_num

private theorem prime14696508785648947961333485069 : Nat.Prime 14696508785648947961333485069 := by
  refine prime_of_lucas 2 94 [2, 2, 3, 3, 23, 18439321, 962584617185895061] ?_ (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    first | exact prime18439321 | exact prime962584617185895061 | norm_num

theorem irreducible_Q_upto_twenty {n : ℕ} (hl : 1 ≤ n) (hu : n ≤ 20) :
    Irreducible (Q ℚ n) := by
  interval_cases n
  · exact irreducible_of_value (-7) 2 (by decide) (by decide) (by decide)
      (by norm_num : Nat.Prime 3) (by decide +kernel)
  · exact irreducible_of_value 7 2 (by decide) (by decide) (by decide)
      (by norm_num : Nat.Prime 29) (by decide +kernel)
  · exact irreducible_of_value (-7) 3 (by decide) (by decide) (by decide)
      (by norm_num : Nat.Prime 101) (by decide +kernel)
  · exact irreducible_of_value 5 1 (by decide) (by decide) (by decide)
      (by norm_num : Nat.Prime 839) (by decide +kernel)
  · exact irreducible_of_value (-8) 2 (by decide) (by decide) (by decide)
      (by norm_num : Nat.Prime 14723) (by decide +kernel)
  · exact irreducible_of_value (-5) 1 (by decide) (by decide) (by decide)
      (by norm_num : Nat.Prime 13397) (by decide +kernel)
  · exact irreducible_of_value (-17) 8 (by decide) (by decide) (by decide)
      prime48585209 (by decide +kernel)
  · exact irreducible_of_value 7 2 (by decide) (by decide) (by decide)
      prime3483299 (by decide +kernel)
  · exact irreducible_Q_of_products (by decide) (by decide +kernel) (by decide +kernel)
  · exact irreducible_Q_of_products (by decide) (by decide +kernel) (by decide +kernel)
  · exact irreducible_Q_of_products (by decide) (by decide +kernel) (by decide +kernel)
  · exact irreducible_Q_of_products (by decide) (by decide +kernel) (by decide +kernel)
  · exact irreducible_of_value 15 10 (by decide) (by decide) (by decide)
      prime209679886419643 (by decide +kernel)
  · exact irreducible_of_value (-71) 4 (by decide) (by decide) (by decide)
      prime20396957676072666501861413 (by decide +kernel)
  · exact irreducible_Q_of_products (by decide) (by decide +kernel) (by decide +kernel)
  · exact irreducible_Q_of_products (by decide) (by decide +kernel) (by decide +kernel)
  · exact irreducible_Q_of_products (by decide) (by decide +kernel) (by decide +kernel)
  · exact irreducible_of_value (-24) 12 (by decide) (by decide) (by decide)
      prime559193340221762270875661 (by decide +kernel)
  · exact irreducible_Q_of_products (by decide) (by decide +kernel) (by decide +kernel)
  · exact irreducible_of_value 27 3 (by decide) (by decide) (by decide)
      prime14696508785648947961333485069 (by decide +kernel)

end TaylorGalois.Catalan.Seki


