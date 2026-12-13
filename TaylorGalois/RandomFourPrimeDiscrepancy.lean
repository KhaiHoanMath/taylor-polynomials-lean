import TaylorGalois.RandomAveragedDiscrepancy
import TaylorGalois.RandomFourPrimeAverage
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The four-prime estimate for arbitrary degree vectors

The existing ordered four-field large-sieve estimate is invariant under
simultaneously permuting primes and denominator degrees. Sorting the
degree vector therefore supplies a bound for every reduced Fourier
average occurring in the actual divisor discrepancy.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

/-- Four dependent coordinates as a nested Cartesian product. -/
def piFourEquiv (A : Fin 4 → Type*) :
    (∀ i, A i) ≃ A 0 × A 1 × A 2 × A 3 where
  toFun u := (u 0,u 1,u 2,u 3)
  invFun u := Fin.cons u.1 (Fin.cons u.2.1 (Fin.cons u.2.2.1
    (Fin.cons u.2.2.2 (fun i => Fin.elim0 i))))
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv u := by rcases u with ⟨a,b,c,e⟩; rfl

/-- Simultaneous reindexing of all prime and degree coordinates leaves the Farey average fixed. -/
theorem jointFareyAverage_equiv {I J : Type*} [Fintype I] [Fintype J] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (p : Fin L → ℝ) (n : ℕ)
    (d : I → ℕ) (e : J ≃ I) :
    jointFareyAverage (fun j => q (e j)) p n (fun j => d (e j)) =
      jointFareyAverage q p n d := by
  have hn : degreeNorm (fun j => q (e j)) (fun j => d (e j)) = degreeNorm q d :=
    Equiv.prod_comp e (fun i => (q i : ℝ)^(d i))
  let E := (Equiv.piCongrLeft (fun i => FareyPair (ZMod (q i)) (d i)) e).symm
  have hw (u : ∀ i, FareyPair (ZMod (q i)) (d i)) :
      seriesFourierWeight (fun j => q (e j)) p n
          (fun j => reciprocalSeries (d (e j)) (E u j).val.1 (E u j).val.2) =
        seriesFourierWeight q p n
          (fun i => reciprocalSeries (d i) (u i).val.1 (u i).val.2) := by
    unfold seriesFourierWeight
    apply prod_congr rfl
    intro j _
    congr 2
    exact Equiv.sum_comp e (fun i =>
      ((PowerSeries.coeff (j.val+1)
        (reciprocalSeries (d i) (u i).val.1 (u i).val.2)).val : ℝ)/q i)
  have hsum := Fintype.sum_bijective E E.bijective
    (fun u => seriesFourierWeight q p n
      (fun i => reciprocalSeries (d i) (u i).val.1 (u i).val.2))
    (fun u => seriesFourierWeight (fun j => q (e j)) p n
      (fun j => reciprocalSeries (d (e j)) (u j).val.1 (u j).val.2))
    (fun u => (hw u).symm)
  unfold jointFareyAverage
  rw [hn,hsum]

/-- The abstract joint average is exactly the four nested sums used by the large sieve. -/
theorem jointFareyAverage_four {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime] (p : Fin L → ℝ) (n : ℕ) (d : Fin 4 → ℕ) :
    jointFareyAverage q p n d =
      fourFareySum p (q 0) (q 1) (q 2) (q 3) (d 0) (d 1) (d 2) (d 3) n /
        ((q 0 : ℝ)^(d 0)*((q 1 : ℝ)^(d 1)*((q 2 : ℝ)^(d 2)*(q 3 : ℝ)^(d 3)))) := by
  let E := piFourEquiv (fun i => FareyPair (ZMod (q i)) (d i))
  have hs := Fintype.sum_bijective E E.bijective
    (fun u => seriesFourierWeight q p n
      (fun i => reciprocalSeries (d i) (u i).val.1 (u i).val.2))
    (fun u => seriesFourierWeight q p n
      (fun i => reciprocalSeries (d i) (E.symm u i).val.1 (E.symm u i).val.2))
    (fun u => by rw [E.symm_apply_apply])
  unfold jointFareyAverage
  calc
    _ = (degreeNorm q d)⁻¹ *
        ∑ u : FareyPair (ZMod (q 0)) (d 0) × FareyPair (ZMod (q 1)) (d 1) ×
          FareyPair (ZMod (q 2)) (d 2) × FareyPair (ZMod (q 3)) (d 3),
          seriesFourierWeight q p n
            (fun i => reciprocalSeries (d i) (E.symm u i).val.1 (E.symm u i).val.2) :=
      congrArg (fun x => (degreeNorm q d)⁻¹*x)
        ((sum_congr (by ext; simp) (fun _ _ => rfl)).trans hs)
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      have hn : degreeNorm q d =
          (q 0 : ℝ)^(d 0)*((q 1 : ℝ)^(d 1)*((q 2 : ℝ)^(d 2)*(q 3 : ℝ)^(d 3))) := by
        simp only [degreeNorm,Fin.prod_univ_four,mul_assoc]
      rw [hn,div_eq_mul_inv,mul_comm]
      congr 1
      unfold fourFareySum
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro e _
      unfold seriesFourierWeight
      refine Eq.trans ?_ (Fin.prod_univ_eq_prod_range
        (fun j => fourierFourProfile p (fareyCoordinate a j) (fareyCoordinate b j)
          (fareyCoordinate c j) (fareyCoordinate e j)) n)
      apply prod_congr rfl
      intro j _
      simp only [Fin.sum_univ_four, E, piFourEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero,
        fourierFourProfile, fareyCoordinate, add_assoc]
      rfl

/-- Full four-prime cutoff estimate for every degree vector, without an ordering assumption. -/
theorem jointFareyAverage_fourPrime_cutoff {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) (d : Fin 4 → ℕ) {n M : ℕ} (hn : 2*M ≤ n) :
    jointFareyAverage q p n d ≤
      (210 : ℝ)^((univ.sup d)-M) * (199/200 : ℝ)^(2*min (univ.sup d) M) := by
  let σ := Tuple.sort d
  have hm : Monotone (d ∘ σ) := Tuple.monotone_sort d
  have hmax : d (σ 3) = univ.sup d := by
    apply le_antisymm (Finset.le_sup (mem_univ _))
    apply Finset.sup_le
    intro i _
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact hm (Fin.le_last j)
  have hc' : Pairwise fun i j => (q (σ i)).Coprime (q (σ j)) :=
    fun i j hij => hc (σ.injective.ne hij)
  have hprod' : q (σ 0)*(q (σ 1)*(q (σ 2)*q (σ 3))) = 210 := by
    have hh : (∏ i, q (σ i)) = 210 := (Equiv.prod_comp σ q).trans hprod
    simpa only [Fin.prod_univ_four,mul_assoc] using hh
  rw [← jointFareyAverage_equiv q p n d σ, jointFareyAverage_four]
  have hh := fourPrime_farey_cutoff_long hp hs h
    (hc' (by decide : (2 : Fin 4) ≠ 3))
    ((hc' (by decide : (1 : Fin 4) ≠ 2)).mul_right (hc' (by decide : (1 : Fin 4) ≠ 3)))
    ((hc' (by decide : (0 : Fin 4) ≠ 1)).mul_right
      ((hc' (by decide : (0 : Fin 4) ≠ 2)).mul_right (hc' (by decide : (0 : Fin 4) ≠ 3))))
    hprod' (hm (by decide : (0 : Fin 4) ≤ 1)) (hm (by decide : (1 : Fin 4) ≤ 2))
    (hm (by decide : (2 : Fin 4) ≤ 3)) hn
  simpa only [Function.comp_apply,hmax] using hh

end TaylorGalois.RandomPolynomial
