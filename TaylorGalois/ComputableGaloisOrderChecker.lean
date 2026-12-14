import TaylorGalois.ComputableGaloisOrderModel
import TaylorGalois.ComputableGaloisChecker

/-! # Primitive-recursive exact Galois-order certificates -/

namespace TaylorGalois.Frequency.Programs.GaloisOrderCode
open PolynomialCode CertificateCode Polynomial GaloisCode

abbrev Packet := PolynomialCode × List PolynomialCode × List PolynomialCode

def actions (P M : PolynomialCode) (e w : List PolynomialCode) : Bool :=
  allBelow (degree M) (fun j => same M (compose M (w.getD j [])) []) &&
    allBelow (degree M) (fun i => allBelow (degree M) (fun j =>
      implies (!(decide (i=j)))
        (!(allBelow (degree P) (fun k =>
          same M (compose (e.getD k []) (w.getD i [])) (compose (e.getD k []) (w.getD j [])))))))

def check (P : PolynomialCode) (c : Packet) : Bool :=
  zeroTest P || (irreducibleIntegerTest c.1 &&
    (listingTest (integerLift c.1) P c.2.1 && actions P (integerLift c.1) c.2.1 c.2.2))

@[fun_prop] theorem actions_primrec {α : Type*} [Primcodable α]
    {P M : α → PolynomialCode} {e w : α → List PolynomialCode}
    (hP : Primrec P) (hM : Primrec M) (he : Primrec e) (hw : Primrec w) :
    Primrec (fun a => actions (P a) (M a) (e a) (w a)) := by unfold actions;fun_prop

theorem check_primrec : Primrec₂ check := by
  change Primrec (fun p : PolynomialCode × Packet => check p.1 p.2)
  unfold check
  fun_prop

theorem actions_iff (P M : PolynomialCode) (e w : List PolynomialCode)
    (hM : (value M).Monic) :
    actions P M e w=true ↔
      GaloisModel.DistinctActions (value M) (value P) (GaloisCode.coords P e) (GaloisCode.coords M w) := by
  simp only [actions,Bool.and_eq_true,allBelow_iff,implies_iff,decide_eq_true_eq,
    bool_not_iff,same_iff _ _ _ hM,value_compose,value_nil,degree_eq,
    GaloisModel.DistinctActions,GaloisCode.coords,Prescription.Effective.compose_eq,
    Prescription.Effective.rat_eq,map_zero]
  constructor
  · rintro ⟨hr,hd⟩
    refine ⟨fun j => hr j.val j.isLt,fun i j hij => ?_⟩
    have h := hd i.val i.isLt j.val j.isLt (fun h => hij (Fin.ext h))
    push_neg at h
    obtain ⟨k,hk,hn⟩ := h
    exact ⟨⟨k,hk⟩,hn⟩
  · rintro ⟨hr,hd⟩
    refine ⟨fun j hj => hr ⟨j,hj⟩,fun i hi j hj hij hall => ?_⟩
    obtain ⟨k,hk⟩ := hd ⟨i,hi⟩ ⟨j,hj⟩ (fun h => hij (congrArg Fin.val h))
    exact hk (hall k.val k.isLt)

/-- A passing nonzero packet gives the exact group order and an exact
separability test on its root list. -/
theorem check_sound (P : PolynomialCode) (c : Packet) (hp : value P≠0)
    (hc : check P c=true) :
    degree (integerLift c.1)=Nat.card (value P).Gal ∧
      (distinct P (integerLift c.1) c.2.1=true ↔ (value P).Separable) := by
  have hz : zeroTest P=false := Bool.eq_false_iff.mpr ((zeroTest_iff P).not.mpr hp)
  simp only [check,hz,Bool.false_or,Bool.and_eq_true] at hc
  obtain ⟨hM,hl,hw⟩ := hc
  obtain ⟨hm,hi⟩ := (irreducibleIntegerTest_iff c.1).mp hM
  have hmodeltest : Prescription.Effective.irreducibleTest (integerValue c.1)=true :=
    (Prescription.Effective.irreducibleTest_iff _).mpr ⟨hm,hi⟩
  obtain ⟨α,hα⟩ := Prescription.Effective.model_of_pass hmodeltest
  have hval : value (integerLift c.1)=Prescription.Effective.liftInt (integerValue c.1) := by
    rw [integerLift_value,Prescription.Effective.liftInt_eq]
  have hmonic : (value (integerLift c.1)).Monic := by rw [integerLift_value];exact hm.map _
  have hα' : Prescription.Effective.Model (value (integerLift c.1)) α := hval.symm ▸ hα
  have hl' := (listingTest_iff _ _ _ hmonic).mp hl
  have hw' := (actions_iff _ _ _ _ hmonic).mp hw
  have ho := GaloisModel.distinctActions_card hp (by simpa [integerLift_value] using hi)
    hα' (GaloisCode.coords P c.2.1) hl' (GaloisCode.coords (integerLift c.1) c.2.2) hw'
  refine ⟨by simpa only [degree_eq] using ho.symm,?_⟩
  rw [distinct_iff _ _ _ hmonic,GaloisModel.distinct_iff hα']
  exact (GaloisModel.listed_separable_iff hp ((hα'.listingTest_iff _ _).mp hl')).symm

private theorem encodedActions (P M : PolynomialCode) {N : ℚ[X]}
    (hN : value M=N) (e : Fin (value P).natDegree → ℚ[X])
    (w : Fin N.natDegree → ℚ[X]) (hw : GaloisModel.DistinctActions N (value P) e w) :
    GaloisModel.DistinctActions (value M) (value P)
      (GaloisCode.coords P (GaloisCode.encodeCoords P e))
      (GaloisCode.coords M (List.ofFn (fun j => encodePolynomial (w j)))) := by
  subst N
  simpa only [GaloisModel.DistinctActions,GaloisCode.coords,GaloisCode.encodeCoords,
    getD_ofFn,value_encodePolynomial] using hw

theorem check_complete (P : PolynomialCode) : ∃ c : Packet,check P c=true := by
  classical
  by_cases hp : value P=0
  · exact ⟨([],[],[]),by simp [check,(zeroTest_iff P).mpr hp]⟩
  obtain ⟨M,α,e,w,hM,hm,hl,hw⟩ := GaloisModel.distinctActions_complete (value P) hp
  let m := encodeIntegerPolynomial M
  let wcode := List.ofFn (fun i => encodePolynomial (w i))
  have hv : value (integerLift m)=Prescription.Effective.liftInt M := by
    simp [m,integerLift_value,Prescription.Effective.liftInt_eq]
  have hmonic : (value (integerLift m)).Monic := hv.symm ▸ hm.monic
  have ht : irreducibleIntegerTest m=true := by
    rw [irreducibleIntegerTest_iff]
    simpa only [m,integerValue_encodeIntegerPolynomial] using
      (Prescription.Effective.irreducibleTest_iff M).mp hM
  refine ⟨(m,GaloisCode.encodeCoords P e,wcode),?_⟩
  simp only [check,Bool.or_eq_true,Bool.and_eq_true]
  right
  refine ⟨ht,(listingTest_iff _ _ _ hmonic).mpr ?_,(actions_iff _ _ _ _ hmonic).mpr ?_⟩
  · change Prescription.Effective.listingTest (value (integerLift m)) (value P)
      (GaloisCode.coords P (GaloisCode.encodeCoords P e))
    simpa only [hv,GaloisCode.coords_encode] using hl
  · exact encodedActions P (integerLift m) hv e w hw

end TaylorGalois.Frequency.Programs.GaloisOrderCode
