import TaylorGalois.PolylogDiscriminant
import TaylorGalois.PolylogReduction
import TaylorGalois.EdgeClassReduction
import TaylorGalois.CountFieldCorr

/-!
# Quadratic tests for odd degree and weight

For a rational twist δ making the discriminant a square, the
squarefree part of δ (−1)^(n/2) n is a quadratic residue at all
admissible primes of the first interval. Its negative is a residue
at those of the second interval. No squarefreeness hypothesis on
the representative is needed.
-/

open Polynomial NumberField
namespace TaylorGalois.Polylog.Test
open Reciprocal

variable {c : ℚ} {p q k n : ℕ} {δ d : ℤ} {t : ℕ}

private theorem correction {K : Type*} [Field K] [CharZero K]
    {v : DiscreteOrder K} (φ : ℚ →+* K)
    {D u E : ℚ} (hk : Odd k) (hn : Odd n) (hn₁ : 1 < n)
    (hsq : IsSquare ((δ:ℚ)*D))
    (hred : v.Red (((-1:K)^(q-p) * (-1:K)^(n/2) * φ D * ((n:K)^k)⁻¹ * (φ u)^2) /
      (φ E)^(n-1)) 1) :
    ∃ r : ℚ, v.Red (φ (r^2)) (↑(δ * (-1)^(n/2) * (n:ℤ) * (-1)^(q-p)) : K) := by
  have hn' : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  have hv : φ E ≠ 0 := by
    intro h
    exact hred.val_one.1 (by rw [h,zero_pow (by omega : n-1 ≠ 0),div_zero])
  obtain ⟨m,hm⟩ : ∃ m, n-1 = 2*m := by obtain ⟨m,hm⟩ := hn; exact ⟨m,by omega⟩
  obtain ⟨l,hl⟩ : ∃ l, k = 2*l+1 := hk
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hsq
  let a := δ * (-1)^(n/2) * (n:ℤ) * (-1)^(q-p)
  have hr := hred.mul (DiscreteOrder.Red.refl v (a:K))
    (fun _ => v.one.ge) (v.int_integral a)
  rw [one_mul] at hr
  refine ⟨y*u / ((n:ℚ)^l*E^m),?_⟩
  convert hr using 1
  have hsign (i : ℕ) : ((-1:K)^i)^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul];simp
  have hs : ((-1:K)^(q-p) * (-1:K)^(n/2)) * (a:K) = (δ:K) * n := by
    unfold a
    push_cast
    calc
      _ = ((-1:K)^(q-p))^2 * ((-1:K)^(n/2))^2 * (δ:K) * n := by ring
      _ = _ := by simp only [hsign,one_mul]
  rw [div_pow,mul_pow,mul_pow,← hy]
  simp only [map_div₀,map_mul,map_intCast,map_natCast,map_pow]
  rw [hm,hl,pow_succ (n:K) (2*l),pow_mul (n:K) 2 l,pow_mul (φ E) 2 m]
  calc
    _ = ((-1:K)^(q-p) * (-1:K)^(n/2) * (a:K)) * φ D * (((n:K)^2)^l*n)⁻¹ * (φ u)^2 /
        ((φ E)^2)^m := by
      rw [hs]
      field_simp
      ring
    _ = _ := by ring

variable (w : Test c k n p q)
include w

private theorem character_square (hc : c ≠ 0) (hk : Odd k) (hn : Odd n) (hp : 2 < p)
    (hsq : IsSquare ((δ:ℚ)*(L c k n).discr)) :
    ∃ y : ZMod p, (↑(δ * (-1)^(n/2) * (n:ℤ) * (-1)^(q-p)) : ZMod p) = y^2 := by
  have : Fact p.Prime := ⟨w.prime⟩
  let f := L c k n
  let K := f.SplittingField
  let φ := algebraMap ℚ K
  have : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨P,hP⟩ := prime_above K w.prime
  let v := orderOfValuation (P.valuation K)
  let e := v.val (p : K)
  have he : 0 < e := order_p_pos P w.prime hP
  have hv : ∀ z : ℚ, z ≠ 0 → v.val (φ z) = e * padicValRat p z :=
    scaled_order K P w.prime hP
  have hs : (f.map φ).Splits := SplittingField.splits f
  have hg : ∀ i ≤ n, 0 < i → (f.map φ).coeff i = ((i:K)^k)⁻¹ := by
    intro i hi hi'
    unfold f
    rw [coeff_map,coeff_L,if_pos hi,if_neg hi'.ne',map_inv₀,map_pow,map_natCast]
  obtain ⟨u,hu⟩ := (w.toShape hc φ v he hv).discr_red hg hp hk hn φ hs
  have hf : 0 < f.natDegree := by unfold f;rw [degree hc];exact hn.pos
  have heval : (f.map φ).eval ((2:K)^k) = φ (f.eval ((2:ℚ)^k)) := by
    rw [← eval₂_at_apply, map_pow,map_ofNat,eval_map]
  rw [discr_map_field φ _ hf,heval] at hu
  obtain ⟨r,hr⟩ := correction φ hk hn (by have := w.right;have := w.cases;omega) hsq hu
  exact Edge.square_mod_of_scaled φ he hv hr


private theorem chi (hc : c ≠ 0) (hk : Odd k) (hn : Odd n) (hp : 2 < p)
    (hδ : ¬(p:ℤ) ∣ δ) (hsq : IsSquare ((δ:ℚ)*(L c k n).discr))
    (he : δ * (-1)^(n/2) * (n:ℤ) = d * (t:ℤ)^2) :
    Sieve.chi (d * (-1)^(q-p)) p = 1 := by
  have : Fact p.Prime := ⟨w.prime⟩
  have hn₀ : (n:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    rintro ⟨a,ha⟩
    have h₁ := w.right
    have h₂ := w.next
    rcases w.cases with hq|⟨hq,_⟩
    · have ha' : 2 ≤ a := by
        by_contra! h
        have := Nat.mul_le_mul_left p (show a ≤ 1 by omega)
        omega
      have := Nat.mul_le_mul_left p ha'
      omega
    · have ha' : 3 ≤ a := by
        by_contra! h
        have := Nat.mul_le_mul_left p (show a ≤ 2 by omega)
        omega
      have := Nat.mul_le_mul_left p ha'
      omega
  have hd : (δ:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hδ
  obtain ⟨y,hy⟩ := w.character_square hc hk hn hp hsq
  have h₀ : (↑(d * (-1)^(q-p)) : ZMod p) * (t:ZMod p)^2 ≠ 0 := by
    rw [Int.cast_mul,mul_right_comm,← Int.cast_natCast,← Int.cast_pow,← Int.cast_mul,← he]
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hn₀)
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨hd',ht⟩ := mul_ne_zero_iff.mp h₀
  rw [he,mul_right_comm,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hy
  rw [Sieve.chi_prime w.prime (w.prime.odd_of_ne_two hp.ne'),primeSymbol,dif_pos w.prime]
  apply (legendreSym.eq_one_iff p hd').mpr
  refine ⟨y/t,?_⟩
  rw [← pow_two,div_pow,← hy,mul_div_cancel_right₀ _ ht]

omit w in
/-- First interval, n/2 < p < n. -/
theorem first_chi (w : Test c k n p p) (hc : c ≠ 0) (hk : Odd k) (hn : Odd n)
    (hp : 2 < p) {δ d : ℤ} {t : ℕ} (hδ : ¬(p:ℤ) ∣ δ)
    (hsq : IsSquare ((δ:ℚ)*(L c k n).discr))
    (he : δ * (-1)^(n/2) * (n:ℤ) = d * (t:ℤ)^2) : Sieve.chi d p = 1 := by
  simpa only [Nat.sub_self,pow_zero,mul_one] using w.chi hc hk hn hp hδ hsq he

omit w in
/-- Second interval, n/3 < p < n/2, with weight at least three. -/
theorem second_chi (w : Test c k n p (2*p)) (hc : c ≠ 0) (hk : Odd k) (hn : Odd n)
    (hp : 2 < p) {δ d : ℤ} {t : ℕ} (hδ : ¬(p:ℤ) ∣ δ)
    (hsq : IsSquare ((δ:ℚ)*(L c k n).discr))
    (he : δ * (-1)^(n/2) * (n:ℤ) = d * (t:ℤ)^2) : Sieve.chi (-d) p = 1 := by
  simpa only [show 2*p-p=p by omega,(w.prime.odd_of_ne_two hp.ne').neg_one_pow,mul_neg_one]
    using w.chi hc hk hn hp hδ hsq he

end TaylorGalois.Polylog.Test
