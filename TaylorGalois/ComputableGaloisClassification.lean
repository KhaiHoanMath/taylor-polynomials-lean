import TaylorGalois.ComputableGaloisOrder
import TaylorGalois.ComputableGaloisDecision
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Computable symmetric, alternating and other rational Galois labels

In degree at least two, the alternating group is the unique index-two
subgroup of the full symmetric group. Exact Galois order and separability
therefore decide the alternating label. Degrees zero
and one retain the conventional overlap of symmetric and alternating
labels; the frequency statements use nonzero coefficients and degrees at
least three, where that overlap cannot occur.
-/

noncomputable section
namespace TaylorGalois.Frequency.Programs.GaloisModel
open Polynomial Equiv Prescription Prescription.Specialization

def Alternating (P : ℚ[X]) : Prop :=
  P.Separable ∧ (Gal.galActionHom P Qbar).range=alternatingGroup (P.rootSet Qbar)

theorem alternating_iff_card {P : ℚ[X]} (hs : P.Separable) (hn : 2≤P.natDegree) :
    (Gal.galActionHom P Qbar).range=alternatingGroup (P.rootSet Qbar) ↔
      2*Nat.card P.Gal=P.natDegree.factorial := by
  classical
  have hc : Nat.card (Gal.galActionHom P Qbar).range=Nat.card P.Gal :=
    (Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective P Qbar)).toEquiv).symm
  have hr : Fintype.card (P.rootSet Qbar)=P.natDegree :=
    card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)
  have hrn : Nat.card (P.rootSet Qbar)=P.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact hr
  let : Nontrivial (P.rootSet Qbar) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hr];omega)
  constructor
  · intro h
    rw [← hc,h]
    rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,hrn]
  · intro h
    apply Perm.eq_alternatingGroup_of_index_eq_two
    have hm := (Gal.galActionHom P Qbar).range.index_mul_card
    rw [hc,Nat.card_perm,hrn] at hm
    have hp : 0<Nat.card P.Gal := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hp (hm.trans h.symm)

theorem symmetric_iff_alternating_small {P : ℚ[X]} (hn : P.natDegree<2) :
    Symmetric P ↔ Alternating P := by
  classical
  have hal (hs : P.Separable) : alternatingGroup (P.rootSet Qbar)=⊤ := by
    let : Subsingleton (P.rootSet Qbar) := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)]
      omega)
    exact Subsingleton.elim _ _
  constructor
  · intro h
    exact ⟨h.1,by rw [hal h.1];exact h.2⟩
  · intro h
    exact ⟨h.1,by rw [← hal h.1];exact h.2⟩

end TaylorGalois.Frequency.Programs.GaloisModel
end

namespace TaylorGalois.Frequency.Programs.GaloisOrderCode
open PolynomialCode CertificateCode

def alternatingResult (P : PolynomialCode) (v : Bool × ℕ) (s : Bool) : Bool :=
  bif decide (degree P<2) then s else v.1 && decide (2*v.2=GaloisCode.factorialCode (degree P))

@[fun_prop] theorem alternatingResult_primrec {α : Type*} [Primcodable α]
    {P : α → PolynomialCode} {v : α → Bool × ℕ} {s : α → Bool}
    (hP : Primrec P) (hv : Primrec v) (hs : Primrec s) :
    Primrec (fun a => alternatingResult (P a) (v a) (s a)) := by
  unfold alternatingResult
  fun_prop

def alternatingTest (P : PolynomialCode) : Bool :=
  alternatingResult P (summary P) (GaloisCode.symmetricTest P)

def otherTest (P : PolynomialCode) : Bool :=
  !(GaloisCode.symmetricTest P || alternatingTest P)

/-- The full triple of labels, with their actual small-degree conventions. -/
def labels (P : PolynomialCode) : Bool × Bool × Bool :=
  (GaloisCode.symmetricTest P,alternatingTest P,otherTest P)

theorem alternatingTest_computable : Computable alternatingTest := by
  have h : Primrec (fun p : PolynomialCode × ((Bool × ℕ) × Bool) =>
      alternatingResult p.1 p.2.1 p.2.2) := by fun_prop
  exact Computable.comp
    (f := fun p : PolynomialCode × ((Bool × ℕ) × Bool) => alternatingResult p.1 p.2.1 p.2.2)
    (g := fun P => (P,(summary P,GaloisCode.symmetricTest P)))
    h.to_comp (Computable.id.pair (summary_computable.pair GaloisCode.symmetricTest_computable))

theorem otherTest_computable : Computable otherTest :=
  Primrec.not.to_comp.comp (Primrec.or.to_comp.comp GaloisCode.symmetricTest_computable alternatingTest_computable)

theorem labels_computable : Computable labels :=
  GaloisCode.symmetricTest_computable.pair (alternatingTest_computable.pair otherTest_computable)

theorem alternatingTest_iff (P : PolynomialCode) :
    alternatingTest P=true ↔ GaloisModel.Alternating (value P) := by
  by_cases hn : (value P).natDegree<2
  · simpa only [alternatingTest,alternatingResult,degree_eq,hn,decide_true,Bool.cond_true,
      GaloisCode.symmetricTest_iff] using GaloisModel.symmetric_iff_alternating_small hn
  have hn' : 2≤(value P).natDegree := by omega
  simp only [alternatingTest,alternatingResult,degree_eq,hn,decide_false,Bool.cond_false,
    Bool.and_eq_true,decide_eq_true_eq,GaloisCode.factorialCode_eq,summary_separable]
  constructor
  · rintro ⟨hs,hc⟩
    refine ⟨hs,(GaloisModel.alternating_iff_card hs hn').mpr ?_⟩
    rwa [summary_order P hs.ne_zero] at hc
  · rintro ⟨hs,hc⟩
    refine ⟨hs,?_⟩
    rw [summary_order P hs.ne_zero]
    exact (GaloisModel.alternating_iff_card hs hn').mp hc

theorem otherTest_iff (P : PolynomialCode) :
    otherTest P=true ↔ ¬(GaloisModel.Symmetric (value P) ∨ GaloisModel.Alternating (value P)) := by
  simp only [otherTest,bool_not_iff,Bool.or_eq_true,GaloisCode.symmetricTest_iff,alternatingTest_iff]

end TaylorGalois.Frequency.Programs.GaloisOrderCode
