import TaylorGalois.CentralSign
import TaylorGalois.PermutationRecognition
import TaylorGalois.FrequencyTransfer

/-!
# The two means on actual polynomial Galois groups

Here the prime witness divides the splitting-field group order.
Both tests take place over the given field. No assertion about the
existence of primes with prescribed Frobenius is needed.
-/

namespace TaylorGalois.Means
open Polynomial Central Frequency Filter Topology
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]

def witness (f : K[X]) : Prop :=
  Irreducible f ∧ ∃ p : ℕ, p.Prime ∧ f.natDegree < 2*p ∧ p+3 ≤ f.natDegree ∧
    p ∣ Nat.card f.Gal

def symmetric (f : K[X]) : Prop := f.Separable ∧ image f = ⊤
def alternating (f : K[X]) : Prop := f.Separable ∧ image f = alt f

theorem labels (f : K[X]) (hn : 8 ≤ f.natDegree) :
    (symmetric f ↔ witness f ∧ ¬ IsSquare f.discr) ∧
    (alternating f ↔ witness f ∧ IsSquare f.discr) := by
  by_cases hs : f.Separable
  · let L := f.SplittingField
    let : Fact ((f.map (algebraMap K L)).Splits) := ⟨SplittingField.splits f⟩
    have he : Fintype.card (f.rootSet L) = f.natDegree :=
      card_rootSet_eq_natDegree hs (SplittingField.splits f)
    have : Nontrivial (f.rootSet L) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hne : alt f ≠ ⊤ := by
      intro h
      have hi := Subgroup.index_eq_one.mpr h
      rw [alt, alternatingGroup.index_eq_two] at hi
      contradiction
    have w : alt f ≤ image f ↔ witness f :=
      gal_alternating_iff_order_witness (E := L) f hs hn
    have d := image_le_alt_iff f hs (by omega)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rintro ⟨_,ht⟩
      refine ⟨w.mp (by rw [ht]; exact le_top), fun h => hne ?_⟩
      have hle := d.mpr h
      rw [ht] at hle
      exact top_unique hle
    · rintro ⟨hw,hd⟩
      exact ⟨hs,(Sign.galois_image_of_alternating_containment (E := L)
        f hs (by omega) (w.mpr hw)).2 hd⟩
    · rintro ⟨_,ht⟩
      exact ⟨w.mp ht.ge,d.mp ht.le⟩
    · rintro ⟨hw,hd⟩
      exact ⟨hs,le_antisymm (d.mpr hd) (w.mpr hw)⟩
  · have hw : ¬ witness f := fun h => hs h.1.separable
    simp [symmetric, alternating, hs, hw]

variable (f : ℕ → K[X])

def S := {n | symmetric (f n)}
def A := {n | alternating (f n)}
def O := (S f ∪ A f)ᶜ
def B := {n | witness (f n)}
def D := {n | IsSquare (f n).discr}

theorem classified (h : ∀ᶠ n in atTop, 8 ≤ (f n).natDegree) :
    Classified (B f) (D f) (S f) (A f) (O f) := by
  unfold Classified
  filter_upwards [h] with n hn
  obtain ⟨hs,ha⟩ := labels (f n) hn
  refine ⟨hs,ha,?_⟩
  change ¬(symmetric (f n) ∨ alternating (f n)) ↔ ¬witness (f n)
  rw [hs,ha]
  tauto

theorem two_means (h : ∀ᶠ n in atTop, 8 ≤ (f n).natDegree) :
    (∃ z, Tendsto (triple (S f) (A f) (O f)) atTop (𝓝 z)) ↔
      (∃ θ, Tendsto (proportion (B f)) atTop (𝓝 θ)) ∧
      (∃ α, Tendsto (proportion (B f ∩ D f)) atTop (𝓝 α)) :=
  (classified f h).converges_iff

theorem limits (h : ∀ᶠ n in atTop, 8 ≤ (f n).natDegree) {θ α : ℝ}
    (ht : Tendsto (proportion (B f)) atTop (𝓝 θ))
    (ha : Tendsto (proportion (B f ∩ D f)) atTop (𝓝 α)) :
    Tendsto (triple (S f) (A f) (O f)) atTop (𝓝 (θ-α,α,1-θ)) :=
  (classified f h).tendsto ht ha

/-- The pairwise disagreement criterion for the actual other frequency. -/
theorem endpoint_iff (h : ∀ᶠ n in atTop, 8 ≤ (f n).natDegree) :
    (Tendsto (freq (O f)) atTop (𝓝 0) ∨ Tendsto (freq (O f)) atTop (𝓝 1)) ↔
      Tendsto (energy (B f)) atTop (𝓝 0) :=
  (classified f h).endpoint_iff

theorem all_endpoint_iff (h : ∀ᶠ n in atTop, 8 ≤ (f n).natDegree) :
    ((∃ z, Tendsto (triple (S f) (A f) (O f)) atTop (𝓝 z)) ∧
      (Tendsto (freq (O f)) atTop (𝓝 0) ∨ Tendsto (freq (O f)) atTop (𝓝 1))) ↔
      Tendsto (energy (B f)) atTop (𝓝 0) ∧
        (∃ α, Tendsto (proportion (B f ∩ D f)) atTop (𝓝 α)) :=
  (classified f h).all_endpoint_iff

end TaylorGalois.Means
