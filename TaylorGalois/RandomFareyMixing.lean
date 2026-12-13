import TaylorGalois.RandomCharacterNumerator
import TaylorGalois.RandomReducedFractionsNonzero
import TaylorGalois.RandomJointMixing
import TaylorGalois.RandomDivisorNumerators

/-!
# Weak mixing for reduced polynomial Fourier fractions

The character corresponding to a reduced fraction is nontrivial exactly
when its denominator has positive degree. The quotient-character block
lemma and Chinese remainders therefore give a strict contraction for each
nonzero tuple of reduced fractions with denominator constants nonzero.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

/-- Quotient character corresponding to a reduced proper polynomial fraction. -/
def fareyCharacter {q d : ℕ} [Fact q.Prime] (u : FareyPair (ZMod q) d) :
    AddChar (AdjoinRoot u.val.2) ℂ :=
  (characterNumeratorEquiv u.val.2 u.property.1).symm
    ⟨u.val.1, mem_degreeLT.mpr (by simpa only [u.property.2.1] using u.property.2.2.1)⟩

theorem fareyCharacter_coeff {q d : ℕ} [Fact q.Prime]
    (u : FareyPair (ZMod q) d) (j : ℕ) :
    scalarPhase (q := q) (fareyCharacter u) ((AdjoinRoot.root u.val.2)^j) =
      PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2) := by
  have hh := characterNumeratorEquiv_symm_coeff u.val.2 u.property.1
    (⟨u.val.1, mem_degreeLT.mpr (by simpa only [u.property.2.1] using u.property.2.2.1)⟩ :
      degreeLT (ZMod q) u.val.2.natDegree) j
  exact hh.trans (congrArg (PowerSeries.coeff (j+1))
    (congrArg (fun k => reciprocalSeries k u.val.1 u.val.2) u.property.2.1))

theorem fareyCharacter_eq_zero_iff {q d : ℕ} [Fact q.Prime]
    (u : FareyPair (ZMod q) d) : fareyCharacter u = 0 ↔ d = 0 := by
  let e := characterNumeratorEquiv u.val.2 u.property.1
  have he : e 0 = 0 := characterNumerator_zero u.val.2
  have hv : (e (fareyCharacter u)).val = u.val.1 :=
    congrArg Subtype.val (e.apply_symm_apply _)
  constructor
  · intro hh
    rw [hh,he] at hv
    exact (fareyPair_numerator_eq_zero_iff u).mp hv.symm
  · intro hh
    apply e.injective
    rw [he]
    apply Subtype.ext
    exact hv.trans ((fareyPair_numerator_eq_zero_iff u).mpr hh)

/-- The elementary count obtained from the proved Farey coefficient injection. -/
theorem card_fareyPair_le {K : Type*} [Field K] [Fintype K] (d : ℕ) :
    Fintype.card (FareyPair K d) ≤ (Fintype.card K)^(2*d) := by
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective (fareyFingerprint (K := K) (d := d))
      fareyFingerprint_injective

/-- A scalar Fourier gap contracts every nontrivial tuple of reduced fractions. -/
theorem farey_seriesFourierWeight_le_of_gap {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ χ : AddChar (ZMod (∏ i, q i)) ℂ, χ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := ∏ i, q i)) χ‖ ≤ β)
    {d : I → ℕ} (hd0 : d ≠ 0) (u : ∀ i, FareyPair (ZMod (q i)) (d i))
    (hu : ∀ i, (u i).val.2.coeff 0 ≠ 0) {D : ℕ} (hd : ∀ i, d i ≤ D) (n : ℕ) :
    seriesFourierWeight q p n
      (fun i => reciprocalSeries (d i) (u i).val.1 (u i).val.2) ≤ β^(n/D) := by
  let ψ : ∀ i, AddChar (AdjoinRoot (u i).val.2) ℂ := fun i => fareyCharacter (u i)
  have hψ : ψ ≠ 0 := by
    intro hh
    apply hd0
    funext i
    exact (fareyCharacter_eq_zero_iff (u i)).mp (congrFun hh i)
  have hh := joint_character_product_le q hc hp hs hβ hgap
    (fun i => (u i).val.2) (fun i => (u i).property.1)
    (fun i => isUnit_iff_ne_zero.mpr (hu i))
    (fun i => (u i).property.2.1.trans_le (hd i)) ψ hψ n
  have he : (∏ j : Fin n, ‖∑ a : Fin L, (p a : ℂ) *
      ∏ i, ψ i ((a.val+1) • (AdjoinRoot.root (u i).val.2)^j.val)‖) =
      seriesFourierWeight q p n
        (fun i => reciprocalSeries (d i) (u i).val.1 (u i).val.2) := by
    unfold seriesFourierWeight
    apply prod_congr rfl
    intro j _
    rw [joint_coefficientTransform q]
    congr 2
    apply sum_congr rfl
    intro i _
    rw [show scalarPhase (q := q i) (ψ i) ((AdjoinRoot.root (u i).val.2)^j.val) =
      PowerSeries.coeff (j.val+1) (reciprocalSeries (d i) (u i).val.1 (u i).val.2)
      from fareyCharacter_coeff (u i) j.val]
  exact he ▸ hh

end TaylorGalois.RandomPolynomial
