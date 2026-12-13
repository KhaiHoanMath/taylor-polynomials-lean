import TaylorGalois.TailLocalOrder
import Mathlib.NumberTheory.RamificationInertia.Valuation

/-!
# Additive orders and ramification indices

The integral normalization of the prime-ideal valuation gives the
ramification index as the order of the rational prime. Restriction
through a number-field extension multiplies all orders by the relative
ramification index.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField IsDedekindDomain WithZero Reciprocal

variable {K : Type*} [Field K] [NumberField K]

theorem order_p_eq_ramification {p : ℕ} (hp : p.Prime)
    (P : HeightOneSpectrum (𝓞 K)) (hP : (p : 𝓞 K) ∈ P.asIdeal) :
    (orderOfValuation (P.valuation K)).val (p : K) =
      (P.asIdeal.ramificationIdx ℤ : ℤ) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : P.asIdeal.LiesOver I := ⟨(Places.over_span hp P.asIdeal hP).symm⟩
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmap : I.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [I, Ideal.map_span]
  have hn : I.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap]
    exact Submodule.span_singleton_eq_bot.mp.mt hp0
  change -(P.valuation K (p : K)).log = _
  rw [← map_natCast (algebraMap (𝓞 K) K) p, P.valuation_of_algebraMap,
    P.intValuation_eq_exp_neg_multiplicity hp0, log_exp, neg_neg,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P.asIdeal hn, hmap]

variable {L : Type*} [Field L] [NumberField L] [Algebra K L]

theorem order_restrict (P : HeightOneSpectrum (𝓞 K))
    (J : HeightOneSpectrum (𝓞 L)) [J.asIdeal.LiesOver P.asIdeal] (x : K) :
    (orderOfValuation (J.valuation L)).val (algebraMap K L x) =
      (P.asIdeal.ramificationIdx' J.asIdeal : ℤ) *
        (orderOfValuation (P.valuation K)).val x := by
  change -(J.valuation L (algebraMap K L x)).log =
    (P.asIdeal.ramificationIdx' J.asIdeal : ℤ) * -(P.valuation K x).log
  rw [← HeightOneSpectrum.valuation_liesOver L P J x, log_pow]
  simp only [nsmul_eq_mul]
  ring

end TaylorGalois.Tail
