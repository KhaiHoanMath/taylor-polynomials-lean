import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithmic Euler product for ideals

Let `w` be a summable nonnegative multiplicative weight on the nonzero
integral ideals of a Dedekind domain. Removing the multiples of a prime
ideal `P` multiplies the sum by `1 - w P`. Removing finitely many primes
and applying Tannery's theorem leaves only the unit ideal. Taking logarithms
then gives the convergent sum over primes.
-/

noncomputable section
open IsDedekindDomain Filter Topology
open scoped Classical nonZeroDivisors

namespace TaylorGalois.PrimeZeta

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Regard a height-one prime as a nonzero integral ideal. -/
def primeND (v : HeightOneSpectrum R) : (Ideal R)⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

theorem primeND_injective : Function.Injective (primeND (R := R)) := by
  intro u v h
  exact HeightOneSpectrum.ext (congrArg Subtype.val h)

private theorem mem_mul_range {v : HeightOneSpectrum R} {I : (Ideal R)⁰}
    (hd : v.asIdeal ∣ I.val) : I ∈ Set.range (fun J : (Ideal R)⁰ => primeND v * J) := by
  obtain ⟨J, hJ⟩ := hd
  have hne : J ≠ 0 := by
    intro h
    exact nonZeroDivisors.coe_ne_zero I (by rw [hJ, h, mul_zero])
  exact ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hne⟩, Subtype.ext hJ.symm⟩

private def avoid (S : Finset (HeightOneSpectrum R)) (I : (Ideal R)⁰) : Prop :=
  ∀ v ∈ S, ¬v.asIdeal ∣ I.val

private theorem avoid_mul {S : Finset (HeightOneSpectrum R)} {v : HeightOneSpectrum R}
    (hv : v ∉ S) (I : (Ideal R)⁰) : avoid S (primeND v * I) ↔ avoid S I := by
  constructor
  · exact fun h u hu huI => h u hu (dvd_mul_of_dvd_right huI v.asIdeal)
  intro h u hu huI
  rcases u.prime.dvd_or_dvd (show u.asIdeal ∣ v.asIdeal * I.val from huI) with huv | hd
  · have e := v.isMaximal.eq_of_le u.isPrime.ne_top (Ideal.dvd_iff_le.mp huv)
    exact hv (HeightOneSpectrum.ext e.symm ▸ hu)
  · exact h u hu hd

section

variable {E : Type*} [NormedCommRing E] [CompleteSpace E]

private def restricted (w : (Ideal R)⁰ → E) (S : Finset (HeightOneSpectrum R))
    (I : (Ideal R)⁰) : E := if avoid S I then w I else 0

variable {w : (Ideal R)⁰ → E} {Z : E}

omit [CompleteSpace E] in
private theorem sieve_product (hw : HasSum w Z) (hm : ∀ I J, w (I * J) = w I * w J)
    (S : Finset (HeightOneSpectrum R)) :
    HasSum (restricted w S) ((∏ v ∈ S, (1 - w (primeND v))) * Z) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : restricted w ∅ = w := by funext I; simp [restricted, avoid]
    simpa [h] using hw
  | @insert v S hv ih =>
    let g (I : (Ideal R)⁰) := if v.asIdeal ∣ I.val then restricted w S I else 0
    have hg : HasSum g (w (primeND v) * ((∏ u ∈ S, (1 - w (primeND u))) * Z)) := by
      refine ((mul_right_injective (primeND v)).hasSum_iff ?_).mp ?_
      · intro I hI
        exact if_neg (mt mem_mul_range hI)
      · have he : g ∘ (fun I => primeND v * I) =
            fun I => w (primeND v) * restricted w S I := by
          funext I
          have hd : v.asIdeal ∣ (primeND v * I).val := dvd_mul_right _ _
          simp only [Function.comp_apply, g, if_pos hd, restricted, avoid_mul hv, hm, mul_ite, mul_zero]
        rw [he]
        exact ih.mul_left _
    have hs : restricted w (insert v S) = fun I => restricted w S I - g I := by
      funext I
      have ha : avoid (insert v S) I ↔ ¬v.asIdeal ∣ I.val ∧ avoid S I := by
        simp [avoid]
      by_cases hd : v.asIdeal ∣ I.val <;> simp [restricted, ha, g, hd]
    rw [hs, Finset.prod_insert hv, mul_assoc, sub_mul, one_mul]
    exact ih.sub hg

omit [CompleteSpace E] in
private theorem restricted_limit (h1 : w 1 = 1) (I : (Ideal R)⁰) :
    Tendsto (fun S => restricted w S I) atTop (𝓝 (if I = 1 then 1 else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases hI : I = 1
  · subst I
    filter_upwards with S
    have ha : avoid S (1 : (Ideal R)⁰) := by
      intro v _ hd
      exact v.prime.not_isUnit (isUnit_of_dvd_one hd)
    simp [restricted, ha, h1]
  have hne : I.val ≠ ⊤ := fun h => hI (Subtype.ext (h.trans Ideal.one_eq_top.symm))
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal I.val hne
  have hb : M ≠ ⊥ := by
    rintro rfl
    exact nonZeroDivisors.coe_ne_zero I (eq_bot_iff.mpr hle)
  let v : HeightOneSpectrum R := ⟨M, hM.isPrime, hb⟩
  filter_upwards [eventually_ge_atTop ({v} : Finset (HeightOneSpectrum R))] with S hS
  have ha : ¬avoid S I := fun h =>
    h v (Finset.singleton_subset_iff.mp hS) (Ideal.dvd_iff_le.mpr hle)
  simp [restricted, ha, hI]

/-- The finite Euler products remove all the nonunit ideals in the limit. -/
theorem tendsto_sieve_product (hw : HasSum w Z) (h1 : w 1 = 1)
    (hm : ∀ I J, w (I * J) = w I * w J) (hn : Summable (fun I => ‖w I‖)) :
    Tendsto (fun S : Finset (HeightOneSpectrum R) =>
      (∏ v ∈ S, (1 - w (primeND v))) * Z) atTop (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence (f := restricted w)
    (g := fun I => if I = 1 then 1 else 0) hn (restricted_limit h1)
    (Eventually.of_forall fun S I => by
      unfold restricted
      split
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _)
  simpa only [tsum_ite_eq, (sieve_product hw hm _).tsum_eq] using h

end

variable {w : (Ideal R)⁰ → ℝ} {Z : ℝ}

/-- The logarithm of the sum of weights is the sum of logarithms of Euler factors. -/
theorem log_euler (hw : HasSum w Z) (h1 : w 1 = 1)
    (hm : ∀ I J, w (I * J) = w I * w J) (hn : ∀ I, 0 ≤ w I)
    (hp : ∀ v, w (primeND v) < 1) :
    HasSum (fun v => -Real.log (1 - w (primeND v))) (Real.log Z) := by
  have hz : 0 < Z := by
    have h := hw.summable.le_tsum 1 (fun I _ => hn I)
    rw [hw.tsum_eq, h1] at h
    exact zero_lt_one.trans_le h
  have hn' : Summable (fun I => ‖w I‖) :=
    hw.summable.congr (fun I => (Real.norm_of_nonneg (hn I)).symm)
  have he := (tendsto_sieve_product hw h1 hm hn').log one_ne_zero
  rw [Real.log_one] at he
  have h := (tendsto_const_nhds (x := Real.log Z)).sub he
  rw [sub_zero] at h
  refine h.congr (fun S => ?_)
  have hnz : ∀ v ∈ S, 1 - w (primeND v) ≠ 0 := fun v _ => (sub_pos.mpr (hp v)).ne'
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr hnz) hz.ne', Real.log_prod hnz,
    Finset.sum_neg_distrib]
  ring

end TaylorGalois.PrimeZeta
