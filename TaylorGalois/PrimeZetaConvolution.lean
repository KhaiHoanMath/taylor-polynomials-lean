import TaylorGalois.PrimeZetaFactor

/-!
# The negative logarithmic derivative as a sum over prime powers

Multiplication by the ideal series turns the sum over powers into an
absolutely convergent sum on pairs. After changing variables from `J` to
`I = P^(m+1) J`, summing first over `(P,m)` gives the differentiated ideal
series. This argument uses only absolute convergence inside `Re s > 1`.
-/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace TaylorGalois.PrimeZeta

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private theorem convolution {B : Type*} (Q : B → (Ideal R)⁰) (c : B → ℂ)
    {w : (Ideal R)⁰ → ℂ} {Z Y : ℂ} (hm : ∀ I J, w (I * J) = w I * w J)
    (hw : HasSum w Z) (hc : HasSum (fun b => c b * w (Q b)) Y) :
    HasSum (fun x : (Ideal R)⁰ × B =>
      if (Q x.2).val ∣ x.1.val then c x.2 * w x.1 else 0) (Z * Y) := by
  let ι : (Ideal R)⁰ × B → (Ideal R)⁰ × B := fun x => (Q x.2 * x.1, x.2)
  have hi : Function.Injective ι := by
    rintro ⟨I,b⟩ ⟨J,d⟩ h
    obtain rfl : b = d := congrArg Prod.snd h
    have he : Q b * I = Q b * J := congrArg Prod.fst h
    exact Prod.ext (mul_left_cancel he) rfl
  refine (hi.hasSum_iff ?_).mp ?_
  · rintro ⟨I,b⟩ h
    apply if_neg
    rintro ⟨J,hJ⟩
    have hne : J ≠ 0 := by
      intro he
      exact nonZeroDivisors.coe_ne_zero I (by rw [hJ, he, mul_zero])
    exact h ⟨(⟨J, mem_nonZeroDivisors_of_ne_zero hne⟩, b), Prod.ext (Subtype.ext hJ.symm) rfl⟩
  · have hs := summable_mul_of_summable_norm (R := ℂ) (f := w) (g := fun b => c b * w (Q b))
      hw.summable.norm hc.summable.norm
    refine (hw.mul hc hs).congr_fun ?_
    rintro ⟨I,b⟩
    have hd : (Q b).val ∣ (Q b * I).val := dvd_mul_right _ _
    simp only [Function.comp_apply, ι, if_pos hd, hm]
    ring

variable (K : Type*) [Field K] [NumberField K]

/-- The prime-power series is the negative logarithmic derivative. -/
theorem pair_log_deriv {s : ℂ} (hs : 1 < s.re) :
    (∑' v : HeightOneSpectrum (𝓞 K), ∑' m : ℕ, (Real.log v.asIdeal.absNorm : ℂ) *
        ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ (m+1)) =
      -(deriv (dedekindZeta K) s) / dedekindZeta K s := by
  let w (I : (Ideal (𝓞 K))⁰) := (I.val.absNorm : ℂ) ^ (-s)
  let Q (b : HeightOneSpectrum (𝓞 K) × ℕ) := primeND b.1 ^ (b.2+1)
  let c (b : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ := Real.log b.1.asIdeal.absNorm
  have hm : ∀ I J, w (I * J) = w I * w J := by
    intro I J
    simp only [w, Submonoid.coe_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have hp (b : HeightOneSpectrum (𝓞 K) × ℕ) :
      w (Q b) = ((b.1.asIdeal.absNorm : ℂ) ^ (-s)) ^ (b.2+1) := by
    simp only [w, Q, SubmonoidClass.coe_pow, primeND, map_pow, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  have hh := (summable_pair K hs).hasSum
  rw [(summable_pair K hs).tsum_prod] at hh
  have hg := convolution Q c hm (ideal_hasSum_complex K hs)
    (hh.congr_fun (g := fun b => c b * w (Q b)) (fun b => by rw [hp]))
  rw [eq_div_iff (zeta_ne_zero K hs), mul_comm]
  refine HasSum.unique (hg.prod_fiberwise ?_) (ideal_log_hasSum_complex K hs)
  intro I
  have hf := (hg.summable.prod_factor I).hasSum
  rw [(hg.summable.prod_factor I).tsum_prod] at hf
  have hq (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
      (Q (v,m)).val = v.asIdeal ^ (m+1) := by
    simp only [Q, SubmonoidClass.coe_pow, primeND]
  have hterm (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
      (if (Q (v,m)).val ∣ I.val then c (v,m) * w I else 0) =
      (if v.asIdeal ^ (m+1) ∣ I.val then (Real.log v.asIdeal.absNorm : ℂ) * w I else 0) := by
    by_cases hd : v.asIdeal ^ (m+1) ∣ I.val <;> simp [hq, c, hd]
  simp only [hterm, log_factor_sum I (w I)] at hf
  exact hf

end TaylorGalois.PrimeZeta
