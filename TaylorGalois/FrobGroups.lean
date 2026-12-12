import TaylorGalois.FrobBridge
import TaylorGalois.FrobSix
import TaylorGalois.FrobTen
import TaylorGalois.SixTenGroup
import TaylorGalois.CentralSmall
import TaylorGalois.CentralOrder
import TaylorGalois.PermutationGalois

/-!
# The central-binomial groups in degrees six and ten

The cycle information comes from powering modulo the reduced reciprocal
polynomial. The two proofs use residue characteristics 5 and 29, respectively.
-/

open Polynomial MulAction
namespace TaylorGalois.Central
open Binomial

set_option maxRecDepth 8192 in
theorem sextic : image (central ℚ 6) = ⊤ := by
  classical
  let K := (central ℚ 6).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal (central ℚ 6)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (((central ℚ 6).map (algebraMap ℚ K)).Splits) :=
    ⟨SplittingField.splits (central ℚ 6)⟩
  have htr := gal_range_pretransitive (E := K) (central ℚ 6) (central_irreducible (by decide))
  have he : Nat.card ((central ℚ 6).rootSet K) = 6 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := K) (separable_central ℚ 6)
      (SplittingField.splits (central ℚ 6))).trans (natDegree_central ℚ 6)
  have h5 : 5 ∣ Nat.card (image (central ℚ 6)) := by
    rw [card_image]
    exact divides (n := 6) (j := 5) (by decide) (by norm_num) (by decide) (by decide)
  obtain ⟨τ,hτ,ho,hf⟩ := frobenius_witness K (p := 5) (n := 6) revSix_separable
  obtain ⟨h,h₁,hd,h₂⟩ := revSix_factor
  rw [show (125 : ℕ) = 5^3 by decide] at h₂
  have hfix := hf 3 h h₁ h₂
  rw [hd] at hfix
  have hdvd := revSix_not_dvd
  rw [show (125 : ℕ) = 5^3 by decide] at hdvd
  have hne : τ^3 ≠ 1 := fun ht => hdvd ((ho 3).mp ht)
  exact six_symmetric_of_frobenius (G := (Gal.galActionHom (central ℚ 6) K).range)
    he h5 hτ hfix hne

set_option maxRecDepth 8192 in
theorem degree_ten : image (central ℚ 10) = ⊤ := by
  classical
  let K := (central ℚ 10).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal (central ℚ 10)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let : Fact (((central ℚ 10).map (algebraMap ℚ K)).Splits) :=
    ⟨SplittingField.splits (central ℚ 10)⟩
  have htr := gal_range_pretransitive (E := K) (central ℚ 10) (central_irreducible (by decide))
  have he : Nat.card ((central ℚ 10).rootSet K) = 10 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := K) (separable_central ℚ 10)
      (SplittingField.splits (central ℚ 10))).trans (natDegree_central ℚ 10)
  obtain ⟨τ,hτ,ho,_⟩ := frobenius_witness K (p := 29) (n := 10) revTen_separable
  have hpow : τ^14 = 1 := (ho 14).mpr revTen_dvd
  have hne : τ^2 ≠ 1 := fun ht => revTen_not_dvd ((ho 2).mp ht)
  have ha := ten_of_frobenius he hτ hpow hne
  exact (classification (n := 10) (by decide) ha).2
    (fun h => (by decide : ¬4 ∣ 10) h.four_dvd)

end TaylorGalois.Central
