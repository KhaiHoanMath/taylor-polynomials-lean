import TaylorGalois.ComputableGaloisModel

/-! # Complete finite algebraic certificates for rational full symmetry -/

namespace TaylorGalois.Frequency.Programs.GaloisModel
open Polynomial Equiv Prescription Prescription.Specialization Prescription.Effective

/-- Equality in the modeled field is checked by rational polynomial division. -/
def Distinct (M P : ℚ[X]) (e : Fin P.natDegree → ℚ[X]) : Prop :=
  ∀ i j, same M (e i) (e j) → i=j

def Moves (M P : ℚ[X]) (e : Fin P.natDegree → ℚ[X])
    (w : Fin P.natDegree → Fin P.natDegree → ℚ[X]) : Prop :=
  ∀ i j, same M (compose M (w i j)) (rat 0) ∧
    ∀ k, same M (compose (e k) (w i j)) (swapCode M (e i) (e j) (e k))

theorem distinct_iff {P M : ℚ[X]} {α : Qbar} (hm : Model M α)
    (e : Fin P.natDegree → ℚ[X]) :
    Distinct M P e ↔ Function.Injective (fun i => aeval α (e i)) := by
  simp only [Distinct,hm.same_iff,Function.Injective]

theorem moves_sound {P M : ℚ[X]} {α : Qbar} (hp : P≠0) (hm : Model M α)
    (e : Fin P.natDegree → ℚ[X]) (hl : listingTest M P e)
    (w : Fin P.natDegree → Fin P.natDegree → ℚ[X]) (hw : Moves M P e w) :
    AllSwaps P := by
  classical
  have hlist := (hm.listingTest_iff P e).mp hl
  intro x y
  obtain ⟨i,hi⟩ := (hlist.root_iff hp x).mp (mem_roots_iff.mp x.property).2
  obtain ⟨j,hj⟩ := (hlist.root_iff hp y).mp (mem_roots_iff.mp y.property).2
  obtain ⟨φ,hφ⟩ := hm.lift _ ((hm.root_iff M (w i j)).mp (hw i j).1)
  refine ⟨φ,fun z => ?_⟩
  obtain ⟨k,hk⟩ := (hlist.root_iff hp z).mp (mem_roots_iff.mp z.property).2
  rw [hk,hi,hj]
  have ht := (hm.same_iff _ _).mp ((hw i j).2 k)
  rw [conjugate_eval hφ.symm,hm.swapCode_eq] at ht
  exact ht

theorem positive_sound {P M : ℚ[X]} {α : Qbar} (hp : P≠0) (hm : Model M α)
    (e : Fin P.natDegree → ℚ[X]) (hl : listingTest M P e)
    (hd : Distinct M P e)
    (w : Fin P.natDegree → Fin P.natDegree → ℚ[X]) (hw : Moves M P e w) :
    Symmetric P :=
  ⟨(listed_separable_iff hp ((hm.listingTest_iff P e).mp hl)).mpr ((distinct_iff hm e).mp hd),
    (allSwaps_iff P).mp (moves_sound hp hm e hl w hw)⟩

theorem positive_complete {P : ℚ[X]} (hP : Symmetric P) :
    ∃ (M : ℤ[X]) (α : Qbar) (e : Fin P.natDegree → ℚ[X])
      (w : Fin P.natDegree → Fin P.natDegree → ℚ[X]),
      irreducibleTest M=true ∧ Model (liftInt M) α ∧ listingTest (liftInt M) P e ∧
        Distinct (liftInt M) P e ∧ Moves (liftInt M) P e w := by
  classical
  have hp := hP.1.ne_zero
  obtain ⟨x,hx⟩ := exists_listing P
  obtain ⟨M,α,e,hM,hm,he,hg⟩ := model_exists x
  have hl : listingTest (liftInt M) P e := by
    rw [hm.listingTest_iff]
    simpa only [he] using hx
  have hd : Distinct (liftInt M) P e := by
    rw [distinct_iff hm e]
    simpa only [he] using (listed_separable_iff hp hx).mp hP.1
  have hs := (allSwaps_iff P).mpr hP.2
  have get (i j : Fin P.natDegree) : ∃ b : ℚ[X],
      same (liftInt M) (compose (liftInt M) b) (rat 0) ∧
        ∀ k, same (liftInt M) (compose (e k) b) (swapCode (liftInt M) (e i) (e j) (e k)) := by
    have hroot (i : Fin P.natDegree) : x i∈P.rootSet Qbar :=
      mem_roots_iff.mpr ⟨hp,(hx.root_iff hp (x i)).mpr ⟨i,rfl⟩⟩
    obtain ⟨φ,hφ⟩ := hs ⟨x i,hroot i⟩ ⟨x j,hroot j⟩
    obtain ⟨b,hb⟩ := hg φ
    refine ⟨b,(hm.root_iff _ _).mpr (by rw [hb];exact hm.root.map φ),fun k => ?_⟩
    rw [hm.same_iff,conjugate_eval hb,hm.swapCode_eq]
    simpa only [he] using hφ ⟨x k,hroot k⟩
  choose w hw using get
  exact ⟨M,α,e,w,hM,hm,hl,hd,hw⟩

theorem negative_sound {P M : ℚ[X]} {α : Qbar} (hp : P≠0)
    (hi : Irreducible M) (hm : Model M α)
    (e : Fin P.natDegree → ℚ[X]) (hl : listingTest M P e)
    (hn : ¬Distinct M P e ∨ M.natDegree<P.natDegree.factorial) : ¬Symmetric P := by
  intro hs
  rcases hn with hn | hn
  · apply hn
    exact (distinct_iff hm e).mpr
      ((listed_separable_iff hp ((hm.listingTest_iff P e).mp hl)).mp hs.1)
  · have hc := model_degree_bound hp hi hm e hl
    rw [(symmetric_iff_card hs.1).mp hs.2] at hc
    exact (not_lt_of_ge hc) hn

theorem negative_complete {P : ℚ[X]} (hp : P≠0) (hn : ¬Symmetric P) :
    ∃ (M : ℤ[X]) (α : Qbar) (e : Fin P.natDegree → ℚ[X]),
      irreducibleTest M=true ∧ Model (liftInt M) α ∧ listingTest (liftInt M) P e ∧
        (¬Distinct (liftInt M) P e ∨ (liftInt M).natDegree<P.natDegree.factorial) := by
  obtain ⟨M,α,e,hM,hm,hl,hdeg⟩ := exists_exact_model P hp
  refine ⟨M,α,e,hM,hm,hl,?_⟩
  by_cases hs : P.Separable
  · right
    have hc := card_lt_of_not_symmetric hs (fun h => hn ⟨hs,h⟩)
    simpa only [liftInt_eq,((irreducibleTest_iff M).mp hM).1.natDegree_map,hdeg] using hc
  · left
    intro hd
    exact hs ((listed_separable_iff hp ((hm.listingTest_iff P e).mp hl)).mpr
      ((distinct_iff hm e).mp hd))

end TaylorGalois.Frequency.Programs.GaloisModel
