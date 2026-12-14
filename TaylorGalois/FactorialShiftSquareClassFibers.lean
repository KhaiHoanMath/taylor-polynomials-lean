import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Finite fibers of square classes of consecutive products

This is the elementary multiplicity argument behind Proposition 4.20 of
Shachar Weinbaum, `Galois Groups of Shifted Exponential Polynomials`,
arXiv:2610.26873v2. It is an exact finite estimate, with no analytic
character or zero-density hypothesis. It does not establish that the
square-discriminant exceptional set has density zero.
-/

namespace TaylorGalois.Mittag.SquareClassFibers
open Nat Finset
open scoped Classical

/-- Cancel a nonzero square multiplier before using squarefreeness. -/
theorem squarefree_dvd_of_scaled_square {d b K : ℕ}
    (hd : Squarefree d) (hb : 0 < b) (hs : IsSquare (b^2*(d*K))) : d ∣ K := by
  obtain ⟨y,hy⟩ := hs
  have hy' : b^2*(d*K)=y^2 := by simpa only [pow_two] using hy
  have hby : b ∣ y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨d*K,hy'.symm⟩
  obtain ⟨z,rfl⟩ := hby
  have hz : d*K=z^2 := Nat.eq_of_mul_eq_mul_left (pow_pos hb 2) (by nlinarith [hy'])
  have hdz : d ∣ z := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨K,hz.symm⟩
  have hzk : z ∣ K := hd.dvd_of_squarefree_of_mul_dvd_mul_right
    (by rw [hz,pow_two])
  exact hdz.trans hzk

/-- The squarefree part of the first term divides the product of the
fixed square-class representative and the small-prime factorial. -/
theorem first_squarefree_part_dvd {x h D d b : ℕ}
    (hh : 0 < h) (hD : 0 < D) (hb : 0 < b) (hd : Squarefree d)
    (hx : b^2*d=x) (hs : IsSquare (D*x.ascFactorial h)) : d ∣ D*h.factorial := by
  let R := (x+1).ascFactorial (h-1)
  have hfac : x.ascFactorial h=x*R := by
    have he := Nat.ascFactorial_mul_ascFactorial x 1 (h-1)
    have hlen : 1+(h-1)=h := by omega
    simpa [hlen,Nat.ascFactorial_succ,R] using he.symm
  have hscaled : IsSquare (b^2*(d*(D*R))) := by
    rw [hfac] at hs
    convert hs using 1 <;> rw [←hx] <;> ring
  have hdR : d ∣ D*R := squarefree_dvd_of_scaled_square hd hb hscaled
  have hQ : D*h.factorial ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hD (Nat.factorial_pos h))
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply (Nat.prod_primeFactors_dvd_iff hQ).mpr
  intro p hp
  have hpd := Nat.mem_primeFactors.mp hp
  apply Nat.mem_primeFactors.mpr
  refine ⟨hpd.1,?_,hQ⟩
  rcases hpd.1.dvd_mul.mp (hpd.2.1.trans hdR) with hpD | hpR
  · exact dvd_mul_of_dvd_left hpD _
  · have hpX : p ∣ x := hpd.2.1.trans ⟨b^2,by nlinarith [hx]⟩
    change p ∣ (x+1).ascFactorial (h-1) at hpR
    rw [Nat.ascFactorial_eq_prod_range] at hpR
    obtain ⟨i,hi,hpi⟩ := (hpd.1.prime.dvd_finsetProd_iff _).mp hpR
    have hpi' : p ∣ i+1 := (Nat.dvd_add_iff_right hpX).mpr (by
      simpa only [add_assoc,add_comm,add_left_comm] using hpi)
    have hple : p ≤ h := (Nat.le_of_dvd (by omega : 0 < i+1) hpi').trans (by
      have := mem_range.mp hi
      omega)
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial hpd.1.pos hple) D

/-- A bounded term in a fixed consecutive-product square class admits
a divisor/square parameterization with explicitly bounded square root. -/
theorem exists_divisor_square_parameter {x h D M : ℕ}
    (hx : 0 < x) (hM : x ≤ M) (hh : 0 < h) (hD : 0 < D)
    (hs : IsSquare (D*x.ascFactorial h)) :
    ∃ d ∈ (D*h.factorial).divisors, ∃ b ∈ Icc 1 M.sqrt,
      Squarefree d ∧ b^2*d=x := by
  obtain ⟨d,b,hd,hb,he,hsf⟩ := Nat.sq_mul_squarefree_of_pos hx
  have hdiv := first_squarefree_part_dvd hh hD hb hsf he hs
  refine ⟨d,Nat.mem_divisors.mpr ⟨hdiv,(Nat.mul_pos hD (Nat.factorial_pos h)).ne'⟩,
    b,mem_Icc.mpr ⟨hb,?_⟩,hsf,he⟩
  apply Nat.le_sqrt'.mpr
  nlinarith [Nat.mul_le_mul_left (b^2) hd]

/-- Exact finite multiplicity bound. The square-class representative
`D` may vary; no uniformity in it is hidden in an implied constant. -/
theorem consecutive_square_class_count (s h D X : ℕ) (hh : 0 < h) (hD : 0 < D) :
    ((Icc 0 X).filter (fun n => IsSquare (D*(n+s+1).ascFactorial h))).card ≤
      (D*h.factorial).divisors.card*(X+s+1).sqrt := by
  let T := (D*h.factorial).divisors ×ˢ Icc 1 (X+s+1).sqrt
  let U := T.image (fun v : ℕ × ℕ => v.2^2*v.1)
  have hcount : ((Icc 0 X).filter
      (fun n => IsSquare (D*(n+s+1).ascFactorial h))).card ≤ U.card := by
    apply card_le_card_of_injOn (fun n => n+s+1)
    · intro n hn
      obtain ⟨hn,hs⟩ := mem_filter.mp hn
      obtain ⟨d,hd,b,hb,_,he⟩ := exists_divisor_square_parameter (M:=X+s+1)
        (by omega : 0 < n+s+1) (by have := (mem_Icc.mp hn).2; omega) hh hD hs
      exact mem_image.mpr ⟨(d,b),mem_product.mpr ⟨hd,hb⟩,he⟩
    · intro n _ m _ he
      dsimp at he
      omega
  calc
    _ ≤ U.card := hcount
    _ ≤ T.card := card_image_le
    _ = (D*h.factorial).divisors.card*(X+s+1).sqrt := by
      simp [T,Nat.card_Icc]

end TaylorGalois.Mittag.SquareClassFibers
