import TaylorGalois.AlphabetFields
import TaylorGalois.TailPositiveFull

/-!
# An unconditional bounded-alphabet lower endpoint

The computable constant word whose polynomial coefficients are all 2
gives the sections 1 + 2X + ⋯ + 2Xⁿ. Their rational Galois groups are Sₙ
for every positive n, by the complete positive rational-family theorem.
Thus the other-group frequency is identically zero over the rationals
and tends to zero over every number field.

This supplies an explicit endpoint word without a probabilistic input.
It does not claim that the endpoint can extend an arbitrary prescribed
prefix; that stronger property is needed for the dense and oscillatory
bounded-alphabet constructions.
-/

namespace TaylorGalois.Alphabet
open Finset Polynomial Filter Topology Frequency

variable {L : ℕ} [NeZero L]

/-- The stored letter 1 represents the actual polynomial coefficient 2. -/
def constantTwoWord (hL : 2 ≤ L) : Word L := fun _ => ⟨1,by omega⟩

noncomputable section

/-- These rows are precisely the first-index positive rational family. -/
theorem constantTwoWord_row (hL : 2 ≤ L) (n : ℕ) :
    row ℚ (constantTwoWord hL) n = Tail.positive 1 1 n := by
  ext i
  simp only [coeff_row,Tail.positive,Tail.sectionPoly,Prescription.trunc,
    Prescription.coeff_segment,Nat.zero_add,Tail.coefficients]
  by_cases hi : i=0
  · subst i
    simp [letter]
  · have h1 : ¬ i<1 := by omega
    norm_num [letter,hi,h1,constantTwoWord]

/-- Every positive-degree row has the full symmetric group. -/
theorem constantTwoWord_symmetric (hL : 2 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    Means.symmetric (row ℚ (constantTwoWord hL) n) := by
  rw [constantTwoWord_row]
  exact Tail.positive_first_symmetric hn

/-- With the paper's convention, every rational other-frequency value is zero. -/
theorem constantTwoWord_rate (hL : 2 ≤ L) (N : ℕ) :
    rate ℚ (constantTwoWord hL) N = 0 := by
  have he : Means.O (row ℚ (constantTwoWord hL)) ∩ Set.Ici 3 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro n ⟨hn,hd⟩
    have hn3 : 3 ≤ n := hd
    apply hn
    exact Or.inl (constantTwoWord_symmetric hL (by omega))
  simp only [rate,freq,he,mean,digit,Set.mem_empty_iff_false,if_false,sum_const_zero,mul_zero]

/-- The same computable word has limiting other frequency zero over every number field. -/
theorem constantTwoWord_tendsto (hL : 2 ≤ L) (F : Type*) [Field F] [NumberField F] :
    Tendsto (rate F (constantTwoWord hL)) atTop (𝓝 0) := by
  apply (zero_iff F _).mp
  have he : rate ℚ (constantTwoWord hL) = (fun _ : ℕ => (0 : ℝ)) :=
    funext (constantTwoWord_rate hL)
  rw [he]
  exact tendsto_const_nhds

/-- Radius one and the lower endpoint, without any random-polynomial hypothesis. -/
theorem constantTwoWord_endpoint (hL : 2 ≤ L) :
    (series (constantTwoWord hL)).radius = 1 ∧
      ∀ (F : Type*) [Field F] [NumberField F],
        Tendsto (rate F (constantTwoWord hL)) atTop (𝓝 0) :=
  ⟨series_radius _,constantTwoWord_tendsto hL⟩

end
end TaylorGalois.Alphabet
