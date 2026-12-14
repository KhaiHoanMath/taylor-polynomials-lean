import TaylorGalois.ComputableGaloisCertificate
import TaylorGalois.ComputableSearch

/-!
# A primitive-recursive two-sided Galois certificate checker

Finite packets certify either full symmetry or its failure. Positive
packets realize all transpositions; negative packets have repeated roots
or a root-containing field of degree below the symmetric order.
-/

namespace TaylorGalois.Frequency.Programs.GaloisCode
open PolynomialCode CertificateCode Polynomial

abbrev Packet := Bool × PolynomialCode × List PolynomialCode × List (List PolynomialCode)

def factorialCode (n : ℕ) : ℕ := Nat.rec 1 (fun k r => (k+1)*r) n

@[simp] theorem factorialCode_eq (n : ℕ) : factorialCode n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factorialCode,Nat.factorial_succ,← ih]

@[fun_prop] theorem factorialCode_primrec : Primrec factorialCode := by
  unfold factorialCode
  apply Primrec.nat_rec₁ 1
  change Primrec (fun p : ℕ × ℕ => (p.1+1)*p.2)
  fun_prop

def distinct (P M : PolynomialCode) (e : List PolynomialCode) : Bool :=
  allBelow (degree P) (fun i => allBelow (degree P) (fun j =>
    implies (same M (e.getD i []) (e.getD j [])) (decide (i=j))))

def moves (P M : PolynomialCode) (e : List PolynomialCode) (w : List (List PolynomialCode)) : Bool :=
  allBelow (degree P) (fun i => allBelow (degree P) (fun j =>
    let b := (w.getD i []).getD j []
    same M (compose M b) [] &&
      allBelow (degree P) (fun k => same M (compose (e.getD k []) b)
        (swap M (e.getD i []) (e.getD j []) (e.getD k [])))))

def check (P : PolynomialCode) (c : Packet) : Bool :=
  bif zeroTest P then !c.1 else
    let M := integerLift c.2.1
    irreducibleIntegerTest c.2.1 &&
      (listingTest M P c.2.2.1 &&
        (bif c.1 then distinct P M c.2.2.1 && moves P M c.2.2.1 c.2.2.2
         else !(distinct P M c.2.2.1) || decide (degree M<factorialCode (degree P))))

@[fun_prop] theorem distinct_primrec {α : Type*} [Primcodable α]
    {P M : α → PolynomialCode} {e : α → List PolynomialCode}
    (hP : Primrec P) (hM : Primrec M) (he : Primrec e) :
    Primrec (fun a => distinct (P a) (M a) (e a)) := by unfold distinct;fun_prop

@[fun_prop] theorem moves_primrec {α : Type*} [Primcodable α]
    {P M : α → PolynomialCode} {e : α → List PolynomialCode}
    {w : α → List (List PolynomialCode)}
    (hP : Primrec P) (hM : Primrec M) (he : Primrec e) (hw : Primrec w) :
    Primrec (fun a => moves (P a) (M a) (e a) (w a)) := by unfold moves;fun_prop

theorem check_primrec : Primrec₂ check := by
  change Primrec (fun p : PolynomialCode × Packet => check p.1 p.2)
  unfold check
  fun_prop

noncomputable def coords (P : PolynomialCode) (e : List PolynomialCode) :
    Fin (value P).natDegree → ℚ[X] := fun i => value (e.getD i.val [])

noncomputable def moveCoords (P : PolynomialCode) (w : List (List PolynomialCode)) :
    Fin (value P).natDegree → Fin (value P).natDegree → ℚ[X] :=
  fun i j => value ((w.getD i.val []).getD j.val [])

theorem distinct_iff (P M : PolynomialCode) (e : List PolynomialCode)
    (hM : (value M).Monic) :
    distinct P M e=true ↔ GaloisModel.Distinct (value M) (value P) (coords P e) := by
  simp only [distinct,allBelow_iff,implies_iff,decide_eq_true_eq,
    same_iff _ _ _ hM,degree_eq]
  constructor
  · intro h i j hij
    exact Fin.ext (h i.val i.isLt j.val j.isLt hij)
  · intro h i hi j hj hij
    exact congrArg Fin.val (h ⟨i,hi⟩ ⟨j,hj⟩ hij)

theorem moves_iff (P M : PolynomialCode) (e : List PolynomialCode)
    (w : List (List PolynomialCode)) (hM : (value M).Monic) :
    moves P M e w=true ↔
      GaloisModel.Moves (value M) (value P) (coords P e) (moveCoords P w) := by
  simp only [moves,allBelow_iff,Bool.and_eq_true,same_iff _ _ _ hM,
    value_compose,value_swap _ _ _ _ hM,degree_eq,GaloisModel.Moves,coords,moveCoords,
    Prescription.Effective.compose_eq,Prescription.Effective.rat_eq,value_nil,map_zero]
  constructor
  · intro h i j
    exact ⟨(h i.val i.isLt j.val j.isLt).1,
      fun k => (h i.val i.isLt j.val j.isLt).2 k.val k.isLt⟩
  · intro h i hi j hj
    exact ⟨(h ⟨i,hi⟩ ⟨j,hj⟩).1,
      fun k hk => (h ⟨i,hi⟩ ⟨j,hj⟩).2 ⟨k,hk⟩⟩

theorem check_sound (P : PolynomialCode) (c : Packet) (hc : check P c=true) :
    (c.1=true ↔ GaloisModel.Symmetric (value P)) := by
  by_cases hp : value P=0
  · have hz : zeroTest P=true := (zeroTest_iff P).mpr hp
    have hc' : c.1=false := by simpa [check,hz] using hc
    have hn : ¬GaloisModel.Symmetric (value P) := fun hs => hs.1.ne_zero hp
    simp [hc',hn]
  have hz : zeroTest P=false := Bool.eq_false_iff.mpr ((zeroTest_iff P).not.mpr hp)
  have hc' := hc
  simp only [check,hz,Bool.cond_false,Bool.and_eq_true] at hc'
  obtain ⟨hM,hl,hh⟩ := hc'
  obtain ⟨hm,hi⟩ := (irreducibleIntegerTest_iff c.2.1).mp hM
  have hmodeltest : Prescription.Effective.irreducibleTest (integerValue c.2.1)=true :=
    (Prescription.Effective.irreducibleTest_iff _).mpr ⟨hm,hi⟩
  obtain ⟨α,hα⟩ := Prescription.Effective.model_of_pass hmodeltest
  have hval : value (integerLift c.2.1)=Prescription.Effective.liftInt (integerValue c.2.1) := by
    rw [integerLift_value,Prescription.Effective.liftInt_eq]
  have hmonic : (value (integerLift c.2.1)).Monic := by rw [integerLift_value];exact hm.map _
  have hα' : Prescription.Effective.Model (value (integerLift c.2.1)) α := hval.symm ▸ hα
  have hl' := (listingTest_iff _ _ _ hmonic).mp hl
  cases hf : c.1 with
  | false =>
    have hn : ¬GaloisModel.Symmetric (value P) := by
      apply GaloisModel.negative_sound hp (by simpa [integerLift_value] using hi) hα'
        (coords P c.2.2.1) hl'
      simp only [hf,Bool.cond_false,Bool.or_eq_true,bool_not_iff,decide_eq_true_eq] at hh
      rcases hh with hh | hh
      · exact Or.inl ((distinct_iff _ _ _ hmonic).not.mp hh)
      · exact Or.inr (by simpa only [degree_eq,factorialCode_eq] using hh)
    simp [hf,hn]
  | true =>
    have hs : GaloisModel.Symmetric (value P) := by
      simp only [hf,Bool.cond_true,Bool.and_eq_true] at hh
      exact GaloisModel.positive_sound hp hα' (coords P c.2.2.1) hl'
        ((distinct_iff _ _ _ hmonic).mp hh.1) (moveCoords P c.2.2.2)
        ((moves_iff _ _ _ _ hmonic).mp hh.2)
    simp [hf,hs]

noncomputable def encodeCoords (P : PolynomialCode) (e : Fin (value P).natDegree → ℚ[X]) :
    List PolynomialCode := List.ofFn (fun i => encodePolynomial (e i))

noncomputable def encodeMoves (P : PolynomialCode)
    (w : Fin (value P).natDegree → Fin (value P).natDegree → ℚ[X]) : List (List PolynomialCode) :=
  List.ofFn (fun i => List.ofFn (fun j => encodePolynomial (w i j)))

@[simp] theorem coords_encode (P : PolynomialCode) (e : Fin (value P).natDegree → ℚ[X]) :
    coords P (encodeCoords P e)=e := by
  funext i
  simp only [coords,encodeCoords,getD_ofFn,value_encodePolynomial]

@[simp] theorem moveCoords_encode (P : PolynomialCode)
    (w : Fin (value P).natDegree → Fin (value P).natDegree → ℚ[X]) :
    moveCoords P (encodeMoves P w)=w := by
  funext i j
  simp only [moveCoords,encodeMoves,getD_ofFn,value_encodePolynomial]

theorem check_complete (P : PolynomialCode) : ∃ c : Packet,check P c=true := by
  classical
  by_cases hp : value P=0
  · exact ⟨(false,[],[],[]),by simp [check,(zeroTest_iff P).mpr hp]⟩
  have hz : zeroTest P=false := Bool.eq_false_iff.mpr ((zeroTest_iff P).not.mpr hp)
  by_cases hs : GaloisModel.Symmetric (value P)
  · obtain ⟨M,α,e,w,hM,hm,hl,hd,hw⟩ := GaloisModel.positive_complete hs
    let m := encodeIntegerPolynomial M
    have hv : value (integerLift m)=Prescription.Effective.liftInt M := by
      simp [m,integerLift_value,Prescription.Effective.liftInt_eq]
    have hmonic : (value (integerLift m)).Monic := hv.symm ▸ hm.monic
    have ht : irreducibleIntegerTest m=true := by
      rw [irreducibleIntegerTest_iff]
      simpa only [m,integerValue_encodeIntegerPolynomial] using
        (Prescription.Effective.irreducibleTest_iff M).mp hM
    refine ⟨(true,m,encodeCoords P e,encodeMoves P w),?_⟩
    simp only [check,hz,Bool.cond_false,Bool.cond_true,Bool.and_eq_true]
    refine ⟨ht,(listingTest_iff _ _ _ hmonic).mpr ?_,
      (distinct_iff _ _ _ hmonic).mpr ?_,(moves_iff _ _ _ _ hmonic).mpr ?_⟩
    · change Prescription.Effective.listingTest (value (integerLift m)) (value P)
        (coords P (encodeCoords P e))
      simpa only [hv,coords_encode] using hl
    · simpa only [hv,coords_encode] using hd
    · simpa only [hv,coords_encode,moveCoords_encode] using hw
  · obtain ⟨M,α,e,hM,hm,hl,hn⟩ := GaloisModel.negative_complete hp hs
    let m := encodeIntegerPolynomial M
    have hv : value (integerLift m)=Prescription.Effective.liftInt M := by
      simp [m,integerLift_value,Prescription.Effective.liftInt_eq]
    have hmonic : (value (integerLift m)).Monic := hv.symm ▸ hm.monic
    have ht : irreducibleIntegerTest m=true := by
      rw [irreducibleIntegerTest_iff]
      simpa only [m,integerValue_encodeIntegerPolynomial] using
        (Prescription.Effective.irreducibleTest_iff M).mp hM
    refine ⟨(false,m,encodeCoords P e,[]),?_⟩
    simp only [check,hz,Bool.cond_false,Bool.and_eq_true,Bool.or_eq_true,
      bool_not_iff,decide_eq_true_eq]
    refine ⟨ht,(listingTest_iff _ _ _ hmonic).mpr ?_,?_⟩
    · change Prescription.Effective.listingTest (value (integerLift m)) (value P)
        (coords P (encodeCoords P e))
      simpa only [hv,coords_encode] using hl
    · rcases hn with hn | hn
      · left
        apply (distinct_iff _ _ _ hmonic).not.mpr
        simpa only [hv,coords_encode] using hn
      · right
        simpa only [degree_eq,factorialCode_eq,hv] using hn

end TaylorGalois.Frequency.Programs.GaloisCode
