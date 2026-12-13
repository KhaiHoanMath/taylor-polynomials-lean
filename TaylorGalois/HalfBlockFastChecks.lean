import TaylorGalois.HalfBlockChecks

/-! # A fixed trial-divisor basis for compact prime certificates

Every integer between 2 and 1400 has a divisor in the explicit list below.
That finite fact and every subsequent primality test are reduced by Lean's
kernel.  No primality assumption about the list itself is needed: its
verified divisor-covering property is what proves the test sound.
-/

namespace TaylorGalois.Primes.HalfBlock

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def trialBasis : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399]

theorem trialBasis_covers :
    (List.range 1401).all (fun m ↦ decide (m < 2) ||
      trialBasis.any (fun d ↦ decide (m % d = 0))) = true := by
  decide +kernel

def fastPrimeCheck (n s : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < (s+1)^2 ∧ s ≤ 1400) &&
    trialBasis.all (fun d ↦ decide (s < d ∨ n % d ≠ 0))

theorem prime_of_fast_check {n s : ℕ} (h : fastPrimeCheck n s = true) : n.Prime := by
  obtain ⟨hn, ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hs, hs'⟩ := of_decide_eq_true hn
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hn, ?_⟩
  intro m hm hms hdiv
  have hms' : m < s+1 := lt_of_le_of_lt hms (Nat.sqrt_lt'.mpr hs)
  have hcover := List.all_eq_true.mp trialBasis_covers m
    (List.mem_range.mpr (by omega : m < 1401))
  rcases Bool.or_eq_true_iff.mp hcover with hlt | hd
  · have hlt' : m < 2 := of_decide_eq_true hlt
    omega
  · obtain ⟨d, hd, hdm⟩ := List.any_eq_true.mp hd
    have hdm' : d ∣ m := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hdm)
    have hdle := Nat.le_of_dvd (by omega : 0 < m) hdm'
    have htest := of_decide_eq_true (List.all_eq_true.mp ht d hd)
    rcases htest with hgt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd (hdm'.trans hdiv))

def fastPairCheck (L U lo s ρ r : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  (fastPrimeCheck x.1.1 r && fastPrimeCheck x.1.2 r) && decide
    ((3*U < 2*x.1.1 ∧ 100*x.1.1+1000 ≤ 199*L ∧
      x.1.1 % 12 = ρ ∧ lo ≤ x.1.1 ∧ x.1.1 < lo+36*s) ∧
     (3*U < 2*x.1.2 ∧ 100*x.1.2+1000 ≤ 199*L ∧
      x.1.2 % 12 = ρ ∧ lo ≤ x.1.2 ∧ x.1.2 < lo+36*s) ∧
     x.1.1+2^x.2.1*3^x.2.2 = x.1.2)

def PairData.ofFastList {L U w ρ : ℕ} (s lo r : ℕ)
    (l : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hs : 0 < s) (hsq : s*s ≤ L) (hc : w+3 ≤ l.length)
    (hsep : (l.map Prod.fst).Pairwise Apart)
    (hv : l.all (fastPairCheck L U lo s ρ r) = true) : PairData L U w ρ :=
  PairData.ofList s lo (l.map Prod.fst) hs hsq (by simpa using hc) hsep (by
    apply List.forall_iff_forall_mem.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have h := List.all_eq_true.mp hv y hy
    obtain ⟨hpq, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hpq
    obtain ⟨hpw, hqw, he⟩ := of_decide_eq_true hr
    exact ⟨⟨prime_of_fast_check hp, hpw⟩, ⟨prime_of_fast_check hq, hqw⟩, y.2.1, y.2.2, he⟩)

def fastShortCheck (L U r p : ℕ) : Bool :=
  fastPrimeCheck p r && decide (31*U < 20*p ∧ 4*p ≤ 7*L)

def ShortData.ofFastList {L U w : ℕ} (r : ℕ) (l : List ℕ)
    (hn : l.Nodup) (hc : w+4 ≤ l.length)
    (hv : l.all (fastShortCheck L U r) = true) : ShortData L U w :=
  ShortData.ofList l hn hc (by
    apply List.forall_iff_forall_mem.mpr
    intro p hp
    obtain ⟨hpr, hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv p hp)
    exact ⟨prime_of_fast_check hpr, of_decide_eq_true hb⟩)

/-- Concatenation lets each small Boolean check be kernel-verified separately. -/
theorem all_flatten_of_blocks {α : Type*} {f : α → Bool} {ls : List (List α)}
    (h : ls.Forall fun l ↦ l.all f = true) : ls.flatten.all f = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
  exact List.all_eq_true.mp (List.forall_iff_forall_mem.mp h l hl) x hx

def PairData.ofFastBlocks {L U w ρ : ℕ} (s lo r : ℕ)
    (ls : List (List ((ℕ × ℕ) × (ℕ × ℕ))))
    (hs : 0 < s) (hsq : s*s ≤ L) (hc : w+3 ≤ ls.flatten.length)
    (hsep : (ls.flatten.map Prod.fst).Pairwise Apart)
    (hv : ls.Forall fun l ↦ l.all (fastPairCheck L U lo s ρ r) = true) :
    PairData L U w ρ :=
  PairData.ofFastList s lo r ls.flatten hs hsq hc hsep (all_flatten_of_blocks hv)

def ShortData.ofFastBlocks {L U w : ℕ} (r : ℕ) (ls : List (List ℕ))
    (hn : ls.flatten.Nodup) (hc : w+4 ≤ ls.flatten.length)
    (hv : ls.Forall fun l ↦ l.all (fastShortCheck L U r) = true) : ShortData L U w :=
  ShortData.ofFastList r ls.flatten hn hc (all_flatten_of_blocks hv)


end TaylorGalois.Primes.HalfBlock
