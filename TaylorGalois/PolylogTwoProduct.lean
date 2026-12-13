import TaylorGalois.PolylogTwoCoeffs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Product of the normalized factors modulo eight

The second symmetric sum can be handled without dividing by two
in the quotient ring. We first evaluate the power sums in a domain,
then map to a ring in which eight vanishes.
-/

namespace TaylorGalois.Polylog.Two
open Finset

variable {R S : Type*} [CommRing R] [CommRing S] {n d D : ℕ}

def flag (n i : ℕ) : ℕ := if i ≤ n then 1 else 0

def A (n d : ℕ) (z : R) : R := z^(n-2*d) + 3*flag n (6*d)*z^(2*d)
def B (n d : ℕ) (z : R) : R :=
  z^(n-3*d) + z^(n-d) + flag n (5*d)*z^d + flag n (7*d)*z^(3*d)

def P (D n d : ℕ) (z : R) : R :=
  z^(n-4*d) * ∑ i ∈ range (n+1), (coeff D d i : R)*z^i

private theorem nat_mod (h8 : (8:S)=0) (t : ℕ) : (t:S) = ((t%8:ℕ):S) := by
  have h := congrArg (fun a : ℕ => (a:S)) (Nat.mod_add_div t 8)
  simpa [h8] using h.symm

private theorem pattern_eval (w : Window n d) (z : S) :
    (∑ i ∈ range (n+1), (pattern d i:S)*z^i) =
      4*z^d + 2*z^(2*d) + 4*z^(3*d) + z^(4*d) +
      4*flag n (5*d)*z^(5*d) + 6*flag n (6*d)*z^(6*d) + 4*flag n (7*d)*z^(7*d) := by
  have hn := w.lower
  simp only [pattern,Nat.cast_add,apply_ite ((↑) : ℕ → S),add_mul,ite_mul,
    Nat.cast_zero,zero_mul,sum_add_distrib,sum_ite_eq',mem_range,Nat.lt_succ_iff]
  simp [flag,ite_mul,mul_ite,show d ≤ n by omega, show 2*d ≤ n by omega,
    show 3*d ≤ n by omega,hn.le]

theorem P_red (w : Window n d) (u : Denom n D) (h8 : (8:S)=0)
    {z : S} (hz : z^n = 1) :
    P D n d z = 1 + 2*A n d z + 4*B n d z := by
  have hs : (∑ i ∈ range (n+1), (coeff D d i:S)*z^i) =
      ∑ i ∈ range (n+1), (pattern d i:S)*z^i := by
    apply sum_congr rfl
    intro i hi
    rw [nat_mod h8 (coeff D d i),coeff_mod w u (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hn := w.lower
  have hp (k : ℕ) (h : k ≤ 4*d) : z^(n-4*d)*z^k = z^(n-(4*d-k)) := by
    rw [← pow_add,show n-4*d+k=n-(4*d-k) by omega]
  have hq (k r : ℕ) (h : k = 4*d+r) : z^(n-4*d)*z^k = z^r := by
    rw [← pow_add,show n-4*d+k=n+r by omega,pow_add,hz,one_mul]
  unfold P A B
  rw [hs,pattern_eval w]
  calc
    _ = 4*(z^(n-4*d)*z^d) + 2*(z^(n-4*d)*z^(2*d)) + 4*(z^(n-4*d)*z^(3*d)) +
        z^(n-4*d)*z^(4*d) + 4*flag n (5*d)*(z^(n-4*d)*z^(5*d)) +
        6*flag n (6*d)*(z^(n-4*d)*z^(6*d)) + 4*flag n (7*d)*(z^(n-4*d)*z^(7*d)) := by ring
    _ = _ := by
      rw [hp d (by omega),hp (2*d) (by omega),hp (3*d) (by omega),hp (4*d) le_rfl,
        show 4*d-d=3*d by omega,show 4*d-2*d=2*d by omega,show 4*d-3*d=d by omega,
        Nat.sub_self,Nat.sub_zero,hz,hq _ d (by omega : 5*d=4*d+d),
        hq _ (2*d) (by omega : 6*d=4*d+2*d),hq _ (3*d) (by omega : 7*d=4*d+3*d)]
      ring

private theorem even_diff (s : Finset ℕ) (a : ℕ → S) :
    ∃ c, (∑ i ∈ s, a i)^2 - ∑ i ∈ s, (a i)^2 = 2*c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert j s hj ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c + a j * ∑ k ∈ s, a k, ?_⟩
    rw [sum_insert hj,sum_insert hj]
    linear_combination hc

private theorem product_trunc (h8 : (8:S)=0) (s : Finset ℕ) (a b : ℕ → S) :
    (∏ i ∈ s, (1 + 2*a i + 4*b i)) =
      1 + 2*(∑ i ∈ s, a i) + 4*(∑ i ∈ s, b i) +
        2*((∑ i ∈ s, a i)^2 - ∑ i ∈ s, (a i)^2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,ih,sum_insert hi,sum_insert hi,sum_insert hi]
    let t := (∑ i ∈ s, a i)
    let u := (∑ i ∈ s, b i)
    let v := (∑ i ∈ s, (a i)^2)
    have hz : (8:S)*(a i*u + b i*t + 2*b i*u + b i*(t^2-v)) = 0 := by rw [h8,zero_mul]
    -- The remaining term has coefficient four, and t²−v is even.
    obtain ⟨c,hc⟩ := even_diff s a
    have hz' : (8:S)*(a i*c) = 0 := by rw [h8,zero_mul]
    unfold t u v at *
    linear_combination hz + hz' + 4*a i*hc


variable [IsDomain R] {z : R} (hz : IsPrimitiveRoot z n) (w : Window n d)
include hz

private theorem vanishes {j : ℕ} (hj : 0 < j) (hj' : j < 2*n) (hne : j ≠ n) :
    (∑ i ∈ range n, (z^i)^j) = 0 := by
  have hnd : ¬n ∣ j := by
    rintro ⟨a,rfl⟩
    have ha : 2 ≤ a := by
      by_contra! he
      rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> simp_all
    have := Nat.mul_le_mul_left n ha
    omega
  have hu : z^j ≠ 1 := mt (hz.pow_eq_one_iff_dvd _).mp hnd
  have hp (i : ℕ) : (z^i)^j = (z^j)^i := by rw [← pow_mul,Nat.mul_comm,pow_mul]
  simp_rw [hp]
  apply (mul_eq_zero.mp (show (z^j-1)*(∑ i ∈ range n, (z^j)^i) = 0 by
    rw [mul_geom_sum,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow,sub_self])).resolve_left
  exact sub_ne_zero.mpr hu

include w

private theorem sums :
    (∑ i ∈ range n, A n d (z^i)) = 0 ∧
    (∑ i ∈ range n, B n d (z^i)) = 0 ∧
    (∑ i ∈ range n, A n d (z^i)^2) = 6*flag n (6*d)*(n:R) := by
  have hd := w.pos
  have hn := w.lower
  have hu (j : ℕ) (hp : 0 < j) (h : j < n) :
      (∑ i ∈ range n, (z^i)^j) = 0 := vanishes hz hp (by omega) h.ne
  refine ⟨?_,?_,?_⟩
  · unfold A
    rw [sum_add_distrib,← mul_sum,hu (n-2*d) (by omega) (by omega),
      hu (2*d) (by omega) (by omega),mul_zero,add_zero]
  · unfold B
    simp only [sum_add_distrib,← mul_sum,hu (n-3*d) (by omega) (by omega),
      hu (n-d) (by omega) (by omega),hu d hd (by omega),hu (3*d) (by omega) (by omega),
      mul_zero,add_zero]
  have hs (i : ℕ) : A n d (z^i)^2 = (z^i)^(2*(n-2*d)) +
      6*flag n (6*d) + (3*(flag n (6*d):R))^2*(z^i)^(4*d) := by
    unfold A
    have hcross : (z^i)^(n-2*d)*(z^i)^(2*d) = 1 := by
      rw [← pow_add,Nat.sub_add_cancel (by omega : 2*d ≤ n), ← pow_mul,
        Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    rw [show 2*(n-2*d)=(n-2*d)*2 by omega,show 4*d=(2*d)*2 by omega,
      pow_mul (z^i) (n-2*d),pow_mul (z^i) (2*d)]
    linear_combination 6*(flag n (6*d):R)*hcross
  simp_rw [hs]
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,hu (4*d) (by omega) hn,
    vanishes hz (by omega : 0<2*(n-2*d)) (by omega) (by omega)]
  ring

/-- The normalized product at all nth roots of unity. -/
theorem product_mod (u : Denom n D) (φ : R →+* S) (h8 : (8:S)=0) :
    φ (∏ i ∈ range n, P D n d (z^i)) = 1 - 12*flag n (6*d)*(n:S) := by
  obtain ⟨ha,hb,hc⟩ := sums hz w
  have h (i : ℕ) : φ (P D n d (z^i)) = 1 + 2*φ (A n d (z^i)) + 4*φ (B n d (z^i)) := by
    have hp : φ (z^i)^n = 1 := by
      rw [← map_pow,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow,map_one]
    have hh := P_red w u h8 hp
    simpa only [P,A,B,map_add,map_pow,map_sum,map_natCast,map_mul,map_ofNat] using hh
  rw [map_prod]
  simp_rw [h]
  rw [product_trunc h8]
  simp only [← map_pow,← map_sum,ha,hb,hc,map_zero,map_mul,map_ofNat,map_natCast]
  ring

end TaylorGalois.Polylog.Two
