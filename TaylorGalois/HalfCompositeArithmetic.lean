import TaylorGalois.HalfInfiniteSelection

/-!
# Divisor avoidance for half-integral sections

Prime divisors shared by the degree and numerator cannot divide an
inertia index. For other divisors, a logarithmic progression estimate
replaces the earlier square-root weight. This leaves an explicit
exponential budget inside the reduced half-integral window.
-/

namespace TaylorGalois.Primes.HalfComposite
open Nat Finset PrimeSupply Reciprocal
open scoped Classical

/-- Every small prime divisor of the degree is supported on the numerator. -/
def SmallPrimeSupport (a : ℤ) (n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → q < 65536 → q ∣ a.natAbs

theorem index_not_dvd_of_numerator {a : ℤ} {n p j q : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpn : n < p)
    (he : a+2*(j:ℤ) = p) (hq : q.Prime) (hqn : q ∣ n)
    (hqa : q ∣ a.natAbs) : ¬q ∣ j := by
  intro hqj
  have ha : (q:ℤ) ∣ a := Int.natCast_dvd.mpr hqa
  have hj : (q:ℤ) ∣ (j:ℤ) := Int.natCast_dvd_natCast.mpr hqj
  have hqp : q ∣ p := Int.natCast_dvd_natCast.mp
    (he ▸ dvd_add ha (dvd_mul_of_dvd_right hj 2))
  have hle := Nat.le_of_dvd hn hqn
  rcases (Nat.dvd_prime hp).mp hqp with h | h
  · exact hq.ne_one h
  · omega

theorem index_not_dvd_small {a : ℤ} {n p j d : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpn : n < p)
    (he : a+2*(j:ℤ) = p) (hs : SmallPrimeSupport a n)
    (hd : 2 ≤ d) (hdn : d ∣ n) (hsmall : d < 65536) : ¬d ∣ j := by
  have hq : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : d.minFac ∣ d := Nat.minFac_dvd d
  have hqa := hs d.minFac hq (hqd.trans hdn)
    ((Nat.minFac_le (by omega)).trans_lt hsmall)
  exact fun h => index_not_dvd_of_numerator hn hp hpn he hq
    (hqd.trans hdn) hqa (hqd.trans h)

/-- If every prime divisor is supported on the numerator, every upper
half-integral inertia index is coprime to the degree. -/
theorem index_coprime_of_support {a : ℤ} {n p j : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpn : n < p)
    (he : a+2*(j:ℤ) = p)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ a.natAbs) : j.Coprime n := by
  apply Nat.coprime_of_dvd
  intro q hq hqj hqn
  exact index_not_dvd_of_numerator hn hp hpn he hq hqn (hs q hq hqn) hqj

def logWeight (q : ℕ) : ℕ := 2*log 2 q+7

private theorem step_bits (q : ℕ) : 2*q*(3*q)*3 ≤ 2^logWeight q := by
  have hq : q ≤ 2^(log 2 q+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  calc
    _ = 18*q^2 := by ring
    _ ≤ 2^5*(2^(log 2 q+1))^2 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hq 2)
    _ = _ := by
      rw [← pow_mul,← pow_add]
      congr 1
      unfold logWeight
      omega

private theorem logarithmic_growth (k : ℕ) (hk : 16 ≤ k) :
    1500*(2*k+7) ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    omega

theorem logWeight_bound {q : ℕ} (hq : 65536 ≤ q) :
    1500*logWeight q ≤ q := by
  have hk : 16 ≤ log 2 q := Nat.le_log_of_pow_le (by decide) hq
  exact (logarithmic_growth _ hk).trans (Nat.pow_log_le_self 2 (by omega))

theorem bad_log_weight {a : ℤ} {n q : ℕ}
    (ha : a.natAbs.Coprime 2) (han : a.natAbs ≤ n)
    (hq : 0 < q) (hqn : q ∣ n) {S : Finset ℕ}
    (hS : ∀ p ∈ S, ∃ j, Witness a 2 n p j ∧ q ∣ j) :
    (∏ p ∈ S,p) ≤ 2^(logWeight q*(n/q)) := by
  let d := 2*q
  have hd : 0 < d := by unfold d; omega
  have shift (i : ℕ) : (a+d:ℤ)+(d:ℤ)*i = a+2*((q*(i+1):ℕ):ℤ) := by
    unfold d
    push_cast
    ring
  rw [pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left (step_bits q) _)
  refine large_factors_upper (a:=a+d) hd ?_ ?_
  · intro i hi
    rw [shift]
    constructor
    · rw [Int.natAbs_pos]
      intro hz
      have he : a = -(2*((q*(i+1):ℕ):ℤ)) := eq_neg_of_add_eq_zero_left hz
      exact nonintegral ha (by decide) (he.symm ▸ dvd_neg.mpr (dvd_mul_right _ _))
    · apply le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      change a.natAbs + 2*(q*(i+1)) ≤ _
      rw [Nat.mul_assoc 3 q,Nat.mul_div_cancel' hqn]
      have hi' : q*(i+1) ≤ n :=
        (Nat.mul_le_mul_left q hi).trans (Nat.mul_div_le _ _)
      omega
  · intro p hp
    obtain ⟨j,w,hdj⟩ := hS p hp
    refine ⟨w.prime,lt_of_le_of_lt (Nat.div_le_self _ _) w.large,j/q-1,?_,?_⟩
    · have := Nat.div_le_div_right w.le (c:=q)
      have := Nat.div_pos (Nat.le_of_dvd w.pos hdj) hq
      omega
    · have hpos := Nat.div_pos (Nat.le_of_dvd w.pos hdj) hq
      rw [shift,Nat.sub_add_cancel hpos,Nat.mul_div_cancel' hdj]
      obtain ⟨c,_,he⟩ := w.special
      norm_num only [Nat.cast_ofNat] at he
      rw [he]
      exact dvd_mul_left _ _

/-- One divisor costs at most `n/1500` bits when all small prime factors
of the degree are supported on the numerator. -/
theorem divisor_cost {a : ℤ} {n d : ℕ}
    (hn : 0 < n) (ha : a.natAbs.Coprime 2) (han : a.natAbs ≤ n)
    (hs : SmallPrimeSupport a n) (hd : 2 ≤ d) (hdn : d ∣ n)
    {S : Finset ℕ}
    (hS : ∀ p ∈ S, ∃ j, Witness a 2 n p j ∧ a+2*(j:ℤ)=p ∧ d ∣ j) :
    (∏ p ∈ S,p) ≤ 2^(n/1500) := by
  by_cases hbig : 65536 ≤ d
  · apply (bad_log_weight ha han (by omega) hdn
      (fun p hp => by obtain ⟨j,w,_,hj⟩ := hS p hp; exact ⟨j,w,hj⟩)).trans
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.le_div_iff_mul_le (by decide)]
    have hh := Nat.mul_le_mul_right (n/d) (logWeight_bound hbig)
    rw [Nat.mul_div_cancel' hdn] at hh
    nlinarith only [hh]
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨j,w,he,hj⟩ := hS p hp
      exact index_not_dvd_small hn w.prime w.large he hs hd hdn (by omega) hj)
    rw [he,prod_empty]
    exact Nat.one_le_pow _ _ (by decide)

end TaylorGalois.Primes.HalfComposite
