import TaylorGalois.TailPositiveSymmetric
import TaylorGalois.TailDyadicExpansion

/-!
# Full symmetric groups for every even positive change index

For k congruent to two modulo four, the cancellation in Swan's
formula is determined by a second-order integer expansion. Its
quotient discriminant has valuation n-2. Combined with the case
where four divides k, this proves the complete positive-family
classification and frequency formula for every even k.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial Filter Topology Frequency

namespace Swan

/-- The valuation identity with the cancelling difference retained. -/
theorem valuation_difference {A s t p : ℕ} [Fact p.Prime] {a b : ℚ} {Q : ℚ[X]}
    (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hA : A = s+t) (hb : b ≠ 0)
    (hQ : 0 < Q.natDegree) (he : Q*(X-1) = threeTerm A s a b)
    (hne : (A:ℚ)^A*b^t - (-1:ℚ)^A*(t:ℚ)^t*(s:ℚ)^s*a^A ≠ 0) :
    Q.discr ≠ 0 ∧ 2 * padicValRat p (Q.eval 1) + padicValRat p Q.discr =
      ((s-1:ℕ):ℤ) * padicValRat p b +
        padicValRat p ((A:ℚ)^A*b^t - (-1:ℚ)^A*(t:ℚ)^t*(s:ℚ)^s*a^A) := by
  let u := (-1:ℚ)^(A*(A-1)/2)*b^(s-1)
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hb)
  have vu : padicValRat p u = ((s-1:ℕ):ℤ) * padicValRat p b := by
    unfold u
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hb)]
    simp only [padicValRat.pow,padicValRat.neg,padicValRat.one,mul_zero,zero_add]
  have H := swan_quotient hs ht hc hA hQ he
  have h0 : (Q.eval 1)^2 * Q.discr ≠ 0 := H.symm ▸ mul_ne_zero hu hne
  have h := congrArg (padicValRat p) H
  rw [padicValRat.mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),
    padicValRat.mul hu hne,padicValRat.pow,Nat.cast_ofNat,vu] at h
  exact ⟨right_ne_zero_of_mul h0,h⟩

end Swan

/-- The formerly cancelling case has exactly discriminant exponent n-2. -/
theorem positive_twice_odd_discr {u n : ℕ} (hu : Odd u) (hn : 2*u ≤ n)
    (hc : (2*u).Coprime (n+1)) :
    (positive 1 (2*u) n).reverse.discr ≠ 0 ∧
      padicValRat 2 (positive 1 (2*u) n).reverse.discr = (n : ℤ)-2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := n+1-2*u
  let v := m+u
  have hu0 : 0 < u := hu.pos
  have hk : 0 < 2*u := by omega
  have hm0 : 0 < m := by dsimp [m]; omega
  have hA : n+1 = m+2*u := by dsimp [m]; omega
  have hA2 : ¬ 2 ∣ n+1 := by
    intro h
    have hd := Nat.dvd_gcd (dvd_mul_right 2 u) h
    rw [hc.gcd_eq_one] at hd
    norm_num at hd
  have hAo : Odd (n+1) := Nat.not_even_iff_odd.mp (fun h => hA2 h.two_dvd)
  have hm : Odd m := by
    apply Nat.not_even_iff_odd.mp
    intro h
    apply hA2
    rw [hA]
    exact dvd_add h.two_dvd (dvd_mul_right 2 u)
  have hmc : m.Coprime (2*u) := by
    dsimp [m]
    rwa [Nat.coprime_sub_self_left (by omega), Nat.coprime_comm]
  let B : ℚ := ((m+2*u : ℕ) : ℚ)^(m+2*u) + (u : ℚ)^(2*u)*(m : ℚ)^m
  have hb := positive_swan_bracket hu hm
  have hB0 : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast hb.1
  have hBv : padicValRat 2 B = 2 * padicValRat 2 (v : ℕ) := by
    have h := hb.2
    push_cast at h
    simpa only [B,v,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h
  let D : ℚ := (n+1 : ℕ)^(n+1)*(-2 : ℚ)^(2*u) -
    (-1 : ℚ)^(n+1)*(2*u : ℕ)^(2*u)*(m : ℚ)^m*(1 : ℚ)^(n+1)
  have hD : D = (2 : ℚ)^(2*u)*B := by
    dsimp [D,B]
    rw [(even_two_mul u).neg_pow, hAo.neg_pow]
    simp only [one_pow, neg_one_mul, mul_one]
    rw [hA]
    push_cast
    rw [mul_pow]
    ring
  have hD0 : D ≠ 0 := by rw [hD]; exact mul_ne_zero (by positivity) hB0
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have hDv : padicValRat 2 D = (2*u : ℕ) + 2*padicValRat 2 (v : ℕ) := by
    rw [hD,padicValRat.mul (by positivity) hB0,padicValRat.pow,vtwo,mul_one,hBv]
  have hv := Swan.valuation_difference (p := 2) (A := n+1) hm0 hk hmc hA
    (a := (1 : ℚ)) (b := (-2 : ℚ)) (by norm_num)
    (Q := (positive 1 (2*u) n).reverse)
    (by rw [reverse_positive_degree 1 hk hn]; omega)
    (by simpa only [Nat.cast_one, one_add_one_eq_two] using reverse_positive_identity 1 hn)
    hD0
  have hq : (positive 1 (2*u) n).reverse.eval 1 = 2*(v : ℕ) := by
    rw [reverse_positive_eval_one 1 hn]
    dsimp [v,m]
    push_cast
    ring
  have hqv : padicValRat 2 ((positive 1 (2*u) n).reverse.eval 1) =
      1+padicValRat 2 (v : ℕ) := by
    rw [hq,padicValRat.mul (by norm_num) (by dsimp [v]; positivity),vtwo]
  have he : ((m-1 : ℕ) : ℤ)+(2*u : ℕ) = n := by
    exact_mod_cast (show m-1+2*u = n by dsimp [m]; omega)
  have h := hv.2
  change _ = ((m-1 : ℕ) : ℤ) * padicValRat 2 (-2) + padicValRat 2 D at h
  rw [hqv,padicValRat.neg,vtwo,mul_one,hDv] at h
  exact ⟨hv.1, by omega⟩

/-- Every coprime positive section with even k has the full symmetric group. -/
theorem positive_even_symmetric {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (he : Even k) (hc : k.Coprime (n+1)) : Means.symmetric (positive 1 k n) := by
  by_cases h4 : 4 ∣ k
  · exact positive_four_symmetric hk hn h4 hc
  obtain ⟨u,hu⟩ := he.two_dvd
  have ho : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro h
    obtain ⟨b,hb⟩ := h.two_dvd
    apply h4
    exact ⟨b, by rw [hu,hb]; ring⟩
  subst k
  apply positive_symmetric_of_discr hk hn hc
  rw [(positive_twice_odd_discr ho hn hc).2]
  omega

/-- Exact classification for every even positive change index. -/
theorem positive_even_symmetric_iff {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (he : Even k) : Means.symmetric (positive 1 k n) ↔ k.Coprime (n+1) :=
  ⟨positive_symmetric_coprime hk hn, positive_even_symmetric hk hn he⟩

/-- The full three-frequency formula for every positive even change index. -/
theorem positive_even_frequency {k : ℕ} (hk : 0 < k) (he : Even k) :
    Tendsto (triple (Means.S (positive 1 k)) (Means.A (positive 1 k))
      (Means.O (positive 1 k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_ge_atTop k] with n hn hc
  exact positive_even_symmetric hk hn he hc

end TaylorGalois.Tail
